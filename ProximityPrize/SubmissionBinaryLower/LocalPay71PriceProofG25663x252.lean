import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay71PriceProofG25663x252
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp2e1ac4c320r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp2e1ac4c320r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp2e1ac4c320r2:FQ.R:=.le (.mul (2) (.k 512)) (.v 0)
private noncomputable def lp2e1ac4c320r3:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def lp2e1ac4c320r4:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp2e1ac4c320r5:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def lp2e1ac4c320r6:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def lp2e1ac4c320r7:FQ.R:=.le (.k 512) (.v 0)
private noncomputable def lp2e1ac4c320r8:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp2e1ac4c320r9:FQ.R:=.le (.v 1) (.k 512)
private noncomputable def lp2e1ac4c320r10:FQ.R:=.le (.v 1) (.mul (2) (.k 512))
private noncomputable def lp2e1ac4c320r11:FQ.R:=.le (.v 1) (.mul (3) (.k 512))
private noncomputable def lp2e1ac4c320r12:FQ.R:=.le (.add (.k 511) (.k 1)) (.v 1)
private noncomputable def lp2e1ac4c320r13:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 255))
private noncomputable def lp2e1ac4c320r14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp2e1ac4c320r15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp2e1ac4c320r16:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp2e1ac4c320r17:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 512)
private noncomputable def lp2e1ac4c320r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 512))
private noncomputable def lp2e1ac4c320r19:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp2e1ac4c320r20:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul (2) (.k 512))
private noncomputable def lp2e1ac4c320r21:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 4)) (.add (.v 3) (.v 2))
private noncomputable def lp2e1ac4c320r22:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp2e1ac4c320r23:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def lp2e1ac4c320r24:FQ.R:=.le (.v 2) (.k 513)
private noncomputable def lp2e1ac4c320r25:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp2e1ac4c320r26:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp2e1ac4c320r27:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp2e1ac4c320r28:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 512))
private noncomputable def lp2e1ac4c320r29:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 63))
private noncomputable def lp2e1ac4c320r30:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp2e1ac4c320r31:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp2e1ac4c320r32:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp2e1ac4c320r33:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp2e1ac4c320r34:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp2e1ac4c320r35:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp2e1ac4c320r36:FQ.R:=.le (.neg (.v 1)) (.v 3)
private noncomputable def lp2e1ac4c320r37:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.k 34)) (.mul (31) (.v 1))) (.v 2)) (.v 5)) (.v 6)
private noncomputable def lp2e1ac4c320r38:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def lp2e1ac4c320r39:FQ.R:=.le (.v 6) (.k 20429)
private noncomputable def lp2e1ac4c320r40:FQ.R:=.le (.v 4) (.neg (.k 5126))
private noncomputable def lp2e1ac4c320r41:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp2e1ac4c320r42:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 4)
private noncomputable def lp2e1ac4c320r43:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 6)) (.v 4))) (.mul (2) (.k 512))
private noncomputable def lp2e1ac4c320r44:FQ.R:=.le (.mul (2) (.add (.k 255) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lp2e1ac4c320r45:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp2e1ac4c320r46:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp2e1ac4c320r47:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp2e1ac4c320r48:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp2e1ac4c320r49:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp2e1ac4c320r50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 512)
private noncomputable def lp2e1ac4c320r51:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp2e1ac4c320r52:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 512))
private noncomputable def lp2e1ac4c320r53:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp2e1ac4c320r54:FQ.R:=.le (.mul (2) (.v 2)) (.v 3)
private noncomputable def lp2e1ac4c320r55:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.k 34)) (.mul (31) (.v 1)))) (.mul (40) (.v 6))) (.k 66)) (.mul (3) (.add (.add (.v 7) (.mul (8) (.v 3))) (.mul (4) (.v 2))))
private noncomputable def lp2e1ac4c320r56:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp2e1ac4c320r57:FQ.R:=.le (.v 5) (.neg (.k 5126))
private noncomputable def lp2e1ac4c320r58:FQ.R:=.le (.v 7) (.k 20433)
private noncomputable def lp2e1ac4c320r59:FQ.R:=.le (.mul (512) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 4) (.v 6)) (.v 5)))
private noncomputable def lp2e1ac4c320r60:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp2e1ac4c320r61:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def lp2e1ac4c320r62:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp2e1ac4c320r63:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp2e1ac4c320r64:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 512))
private noncomputable def lp2e1ac4c320r65:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def lp2e1ac4c320r66:FQ.R:=.le (.v 7) (.k 511)
private noncomputable def lp2e1ac4c320r67:FQ.R:=.le (.k 512) (.v 5)
private noncomputable def lp2e1ac4c320r68:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 6))
private noncomputable def lp2e1ac4c320r69:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp2e1ac4c320r70:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp2e1ac4c320r71:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp2e1ac4c320r72:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def lp2e1ac4c320r73:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp2e1ac4c320r74:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 512))
private noncomputable def lp2e1ac4c320r75:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 178))
private noncomputable def lp2e1ac4c320r76:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp2e1ac4c320r77:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp2e1ac4c320r78:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp2e1ac4c320r79:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 512))
private noncomputable def lp2e1ac4c320r80:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp2e1ac4c320r81:FQ.R:=.le (.v 8) (.k 358)
private noncomputable def lp2e1ac4c320r82:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (24182896868) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-25928612231) (.v 2))) (.mul (4731208599) (.v 3))) (.mul (30000008000) (.sub (.v 4) (.v 5)))) (.mul (-30000000000) (.v 6))) (.mul (4731200599) (.sub (.v 7) (.v 5)))) (.mul (7642082630) (.v 8))) (.mul (1696473267) (.v 9))) (.mul (2660711447) (.v 10))) (.mul (30000000100) (.v 11))) (.mul (1988893509) (.v 12))) (.mul (1687315469) (.v 13))) (.mul (279887401) (.v 14))) (.mul (746032205) (.v 15))) (.k 0)
private noncomputable def lp2e1ac4c320r83:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp2e1ac4c320r84:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp2e1ac4c320r85:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp2e1ac4c320r86:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp2e1ac4c320r87:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp2e1ac4c320r88:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp2e1ac4c320r89:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp2e1ac4c320r90:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp2e1ac4c320r91:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp2e1ac4c320r92:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp2e1ac4c320r93:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp2e1ac4c320r94:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp2e1ac4c320r95:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp2e1ac4c320r96:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp2e1ac4c320r97:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def lp2e1ac4c320r98:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def lp2e1ac4c320r99:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def lp2e1ac4c320r100:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp2e1ac4c320r101:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp2e1ac4c320r102:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp2e1ac4c320r103:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lp2e1ac4c320r104:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def lp2e1ac4c320r105:FQ.R:=.le (.mul (-4) (.k 512)) (.v 15)
private noncomputable def lp2e1ac4c320r106:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp2e1ac4c320r107:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp2e1ac4c320r108:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp2e1ac4c320r109:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp2e1ac4c320r110:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lp2e1ac4c320r111:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp2e1ac4c320r112:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp2e1ac4c320r113:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp2e1ac4c320r114:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp2e1ac4c320r115:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp2e1ac4c320r116:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp2e1ac4c320r117:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp2e1ac4c320r118:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp2e1ac4c320r119:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp2e1ac4c320r120:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp2e1ac4c320r121:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp2e1ac4c320r122:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp2e1ac4c320r123:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def lp2e1ac4c320r124:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp2e1ac4c320r125:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp2e1ac4c320r126:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 512))
private noncomputable def lp2e1ac4c320r127:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp2e1ac4c320r128:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp2e1ac4c320r129:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp2e1ac4c320r130:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp2e1ac4c320r131:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp2e1ac4c320r132:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp2e1ac4c320r133:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def lp2e1ac4c320r134:FQ.R:=.le (.mul (-4) (.k 512)) (.v 14)
private noncomputable def lp2e1ac4c320r135:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp2e1ac4c320r136:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def lp2e1ac4c320r137:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp2e1ac4c320r138:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp2e1ac4c320r139:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp2e1ac4c320r140:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def lp2e1ac4c320r141:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def lp2e1ac4c320r142:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp2e1ac4c320r143:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp2e1ac4c320r144:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp2e1ac4c320r145:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp2e1ac4c320r146:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp2e1ac4c320r147:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp2e1ac4c320r148:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp2e1ac4c320r149:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp2e1ac4c320r150:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp2e1ac4c320r151:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp2e1ac4c320r152:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp2e1ac4c320r153:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp2e1ac4c320r154:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp2e1ac4c320r155:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp2e1ac4c320r156:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp2e1ac4c320r157:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp2e1ac4c320r158:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp2e1ac4c320r159:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp2e1ac4c320r160:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp2e1ac4c320r161:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def lp2e1ac4c320r162:FQ.R:=.le (.mul (-8) (.k 512)) (.v 14)
private noncomputable def lp2e1ac4c320r163:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2e1ac4c320r164:FQ.R:=.le (.mul (-12) (.k 512)) (.v 14)
private noncomputable def lp2e1ac4c320r165:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp2e1ac4c320r166:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp2e1ac4c320r167:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lp2e1ac4c320r168:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (24182896868) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-25928612231) (.v 2))) (.mul (4731208599) (.v 3))) (.mul (30000008000) (.sub (.v 4) (.v 5)))) (.mul (-30000000000) (.v 6))) (.mul (4731200599) (.sub (.v 7) (.v 5)))) (.mul (7642082630) (.v 8))) (.mul (5000) (.v 6))) (.mul (1696473267) (.v 9))) (.mul (2660711447) (.v 10))) (.mul (-26726984124) (.v 11))) (.mul (30000000100) (.v 12))) (.mul (1988893509) (.v 13))) (.mul (1687315469) (.v 14))) (.mul (279887401) (.v 15))) (.mul (746032205) (.v 16))) (.k 0)
private noncomputable def lp2e1ac4c320r169:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def lp2e1ac4c320r170:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp2e1ac4c320r171:FQ.R:=.le (.add (.mul (-12) (.k 512)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp2e1ac4c320r172:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp2e1ac4c320r173:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def lp2e1ac4c320r174:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def lp2e1ac4c320r175:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.neg (.k 49)))
private noncomputable def lp2e1ac4c320r176:FQ.R:=.le (.v 7) (.neg (.k 5126))
private noncomputable def lp2e1ac4c320r177:FQ.R:=.le (.mul (512) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2e1ac4c320r178:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def lp2e1ac4c320r179:FQ.R:=.le (.add (.k 20429) (.k 1)) (.v 9)
private noncomputable def lp2e1ac4c320r180:FQ.R:=.le (.add (.neg (.k 5126)) (.k 1)) (.v 7)
private noncomputable def lp2e1ac4c320r181:FQ.R:=.le (.mul (-12) (.k 512)) (.v 15)
private noncomputable def lp2e1ac4c320r182:FQ.R:=.le (.mul (-6) (.k 512)) (.v 16)
private noncomputable def lp2e1ac4c320r183:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def lp2e1ac4c320r184:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp2e1ac4c320r185:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def lp2e1ac4c320r186:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp2e1ac4c320r187:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def lp2e1ac4c320r188:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def lp2e1ac4c320r189:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2e1ac4c320r190:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 512))) (.v 15)
private noncomputable def lp2e1ac4c320r191:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp2e1ac4c320r192:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp2e1ac4c320r193:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def lp2e1ac4c320r194:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp2e1ac4c320r195:FQ.R:=.le (.mul (4) (.k 512)) (.v 13)
private noncomputable def lp2e1ac4c320r196:FQ.R:=.le (.mul (3) (.k 512)) (.v 14)
private noncomputable def lp2e1ac4c320r197:FQ.R:=.le (.mul (9) (.k 512)) (.v 15)
private noncomputable def lp2e1ac4c320r198:FQ.R:=.le (.mul (15) (.k 512)) (.v 16)
private noncomputable def lp2e1ac4c320r199:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp2e1ac4c320r200:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def lp2e1ac4c320r201:FQ.R:=.le (.mul (0) (.k 512)) (.v 15)
private noncomputable def lp2e1ac4c320r202:FQ.R:=.le (.mul (-2) (.k 512)) (.v 16)
private noncomputable def lp2e1ac4c320r203:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def lp2e1ac4c320r204:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def lp2e1ac4c320r205:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def lp2e1ac4c320r206:FQ.R:=.le (.v 9) (.k 20433)
private noncomputable def lp2e1ac4c320r207:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def lp2e1ac4c320r208:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def lp2e1ac4c320r209:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp2e1ac4c320r210:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def lp2e1ac4c320r211:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def lp2e1ac4c320r212:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp2e1ac4c320r213:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def lp2e1ac4c320r214:FQ.R:=.le (.add (.k 513) (.k 1)) (.v 4)
private noncomputable def lp2e1ac4c320r215:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp2e1ac4c320r216:FQ.R:=.le (.mul (5) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2e1ac4c320r217:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2e1ac4c320r218:FQ.R:=.le (.neg (.k 512)) (.v 14)
private noncomputable def lp2e1ac4c320r219:FQ.R:=.le (.mul (-5) (.k 512)) (.v 15)
private noncomputable def lp2e1ac4c320r220:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp2e1ac4c320r221:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def lp2e1ac4c320r222:FQ.R:=.le (.mul (2) (.k 512)) (.v 13)
private noncomputable def lp2e1ac4c320r223:FQ.R:=.le (.mul (2) (.k 512)) (.v 15)
private noncomputable def lp2e1ac4c320r224:FQ.R:=.le (.v 17) (.mul (2) (.k 512))
private noncomputable def lp2e1ac4c320r225:FQ.R:=.le (.mul (0) (.k 512)) (.v 16)
private noncomputable def lp2e1ac4c320r226:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def lp2e1ac4c320r227:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lp2e1ac4c320r228:FQ.R:=.le (.mul (3) (.k 512)) (.v 16)
private noncomputable def lp2e1ac4c320r229:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp2e1ac4c320r230:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp2e1ac4c320r231:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def lp2e1ac4c320r232:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def lp2e1ac4c320r233:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def lp2e1ac4c320r234:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def lp2e1ac4c320r235:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def lp2e1ac4c320r236:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def lp2e1ac4c320r237:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp2e1ac4c320r238:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def lp2e1ac4c320r239:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def lp2e1ac4c320r240:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def lp2e1ac4c320r241:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def lp2e1ac4c320r242:FQ.R:=.le (.v 9) (.k 1653)
private noncomputable def lp2e1ac4c320r243:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def lp2e1ac4c320r244:FQ.R:=.le (.v 3) (.k 426)
private noncomputable def lp2e1ac4c320r245:FQ.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def lp2e1ac4c320r246:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp2e1ac4c320r247:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp2e1ac4c320r248:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def lp2e1ac4c320r249:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp2e1ac4c320r250:FQ.R:=.le (.mul (-8) (.k 512)) (.v 15)
private noncomputable def lp2e1ac4c320r251:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp2e1ac4c320r252:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2e1ac4c320r253:FQ.R:=.le (.mul (-4) (.k 512)) (.v 16)
private noncomputable def lp2e1ac4c320r254:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp2e1ac4c320r255:FQ.R:=.le (.v 18) (.k 512)
private noncomputable def lp2e1ac4c320r256:FQ.R:=.le (.v 18) (.mul (2) (.k 512))
private noncomputable def lp2e1ac4c320r257:FQ.R:=.le (.v 18) (.mul (3) (.k 512))
private noncomputable def lp2e1ac4c320r258:FQ.R:=.le (.sub (.v 18) (.k 512)) (.v 13)
private noncomputable def lp2e1ac4c320r259:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp2e1ac4c320r260:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def lp2e1ac4c320r261:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp2e1ac4c320r262:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def lp2e1ac4c320r263:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def lp2e1ac4c320r264:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp2e1ac4c320r265:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp2e1ac4c320r266:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp2e1ac4c320r267:FQ.R:=.le (.mul (4) (.v 11)) (.v 17)
private noncomputable def lp2e1ac4c320r268:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lp2e1ac4c320r269:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def lp2e1ac4c320r270:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 17))) (.v 15)
private noncomputable def lp2e1ac4c320r271:FQ.R:=.le (.mul (4) (.v 11)) (.v 18)
private noncomputable def lp2e1ac4c320r272:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp2e1ac4c320r273:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def lp2e1ac4c320r274:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def lp2e1ac4c320r275:FQ.R:=.le (.sub (.v 19) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp2e1ac4c320r276:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def lp2e1ac4c320r277:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def lp2e1ac4c320r278:FQ.R:=.le (.v 19) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lp2e1ac4c320r279:FQ.R:=.le (.mul (4) (.v 11)) (.v 19)
@[reducible] private noncomputable def lp2e1ac4c320c0:List FQ.C:=[⟨[lp2e1ac4c320r0,lp2e1ac4c320r1],[1,1]⟩,⟨[lp2e1ac4c320r1,lp2e1ac4c320r0],[1,1]⟩,⟨[lp2e1ac4c320r2,lp2e1ac4c320r3],[1,1]⟩]
private theorem lp2e1ac4c320k0:FQ.allOk 1 lp2e1ac4c320c0=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c1:List FQ.C:=[⟨[lp2e1ac4c320r4,lp2e1ac4c320r5,lp2e1ac4c320r6],[2,1,1]⟩,⟨[lp2e1ac4c320r7,lp2e1ac4c320r8,lp2e1ac4c320r9],[4,1,1]⟩,⟨[lp2e1ac4c320r7,lp2e1ac4c320r8,lp2e1ac4c320r10],[4,1,1]⟩,⟨[lp2e1ac4c320r7,lp2e1ac4c320r8,lp2e1ac4c320r11],[4,1,1]⟩,⟨[lp2e1ac4c320r4,lp2e1ac4c320r12,lp2e1ac4c320r13],[1,1,1]⟩]
private theorem lp2e1ac4c320k1:FQ.allOk 2 lp2e1ac4c320c1=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c2:List FQ.C:=[⟨[lp2e1ac4c320r14,lp2e1ac4c320r15],[1,1]⟩,⟨[lp2e1ac4c320r16,lp2e1ac4c320r17],[1,1]⟩,⟨[lp2e1ac4c320r18,lp2e1ac4c320r19],[1,1]⟩,⟨[lp2e1ac4c320r19,lp2e1ac4c320r18],[1,1]⟩]
private theorem lp2e1ac4c320k2:FQ.allOk 3 lp2e1ac4c320c2=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c3:List FQ.C:=[⟨[lp2e1ac4c320r7,lp2e1ac4c320r20,lp2e1ac4c320r21,lp2e1ac4c320r22,lp2e1ac4c320r23,lp2e1ac4c320r24],[12,1,6,-6,2,10]⟩]
private theorem lp2e1ac4c320k3:FQ.allOk 5 lp2e1ac4c320c3=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c4:List FQ.C:=[⟨[lp2e1ac4c320r25,lp2e1ac4c320r26,lp2e1ac4c320r27,lp2e1ac4c320r28,lp2e1ac4c320r29],[4,4,4,1,4]⟩,⟨[lp2e1ac4c320r4,lp2e1ac4c320r30,lp2e1ac4c320r31,lp2e1ac4c320r32,lp2e1ac4c320r22,lp2e1ac4c320r33],[2,1,1,1,-3,1]⟩]
private theorem lp2e1ac4c320k4:FQ.allOk 6 lp2e1ac4c320c4=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c5:List FQ.C:=[⟨[lp2e1ac4c320r25,lp2e1ac4c320r34,lp2e1ac4c320r35,lp2e1ac4c320r36,lp2e1ac4c320r37,lp2e1ac4c320r38,lp2e1ac4c320r39,lp2e1ac4c320r40],[39,38,1,8,1,1,1,4]⟩,⟨[lp2e1ac4c320r25,lp2e1ac4c320r34,lp2e1ac4c320r35,lp2e1ac4c320r41,lp2e1ac4c320r38,lp2e1ac4c320r42,lp2e1ac4c320r43,lp2e1ac4c320r44],[14,4,2,2,2,6,1,2]⟩]
private theorem lp2e1ac4c320k5:FQ.allOk 7 lp2e1ac4c320c5=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c6:List FQ.C:=[⟨[lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r45,lp2e1ac4c320r46,lp2e1ac4c320r47,lp2e1ac4c320r48,lp2e1ac4c320r49,lp2e1ac4c320r50,lp2e1ac4c320r51],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r45,lp2e1ac4c320r46,lp2e1ac4c320r47,lp2e1ac4c320r48,lp2e1ac4c320r49,lp2e1ac4c320r52,lp2e1ac4c320r51],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r45,lp2e1ac4c320r46,lp2e1ac4c320r47,lp2e1ac4c320r48,lp2e1ac4c320r49,lp2e1ac4c320r53,lp2e1ac4c320r51],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp2e1ac4c320r25,lp2e1ac4c320r34,lp2e1ac4c320r54,lp2e1ac4c320r55,lp2e1ac4c320r56,lp2e1ac4c320r57,lp2e1ac4c320r58,lp2e1ac4c320r59],[155,155,6,1,30,60,3,10]⟩,⟨[lp2e1ac4c320r25,lp2e1ac4c320r34,lp2e1ac4c320r35,lp2e1ac4c320r46,lp2e1ac4c320r60,lp2e1ac4c320r61,lp2e1ac4c320r62,lp2e1ac4c320r63,lp2e1ac4c320r64],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp2e1ac4c320r25,lp2e1ac4c320r34,lp2e1ac4c320r35,lp2e1ac4c320r46,lp2e1ac4c320r60,lp2e1ac4c320r61,lp2e1ac4c320r62,lp2e1ac4c320r63,lp2e1ac4c320r65],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp2e1ac4c320r25,lp2e1ac4c320r34,lp2e1ac4c320r35,lp2e1ac4c320r46,lp2e1ac4c320r60,lp2e1ac4c320r61,lp2e1ac4c320r63,lp2e1ac4c320r52,lp2e1ac4c320r66],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lp2e1ac4c320r25,lp2e1ac4c320r34,lp2e1ac4c320r35,lp2e1ac4c320r41,lp2e1ac4c320r67,lp2e1ac4c320r42,lp2e1ac4c320r68,lp2e1ac4c320r43,lp2e1ac4c320r69],[14,6,2,2,2,5,-1,1,1]⟩]
private theorem lp2e1ac4c320k6:FQ.allOk 8 lp2e1ac4c320c6=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c7:List FQ.C:=[⟨[lp2e1ac4c320r4,lp2e1ac4c320r30,lp2e1ac4c320r45,lp2e1ac4c320r46,lp2e1ac4c320r70,lp2e1ac4c320r71,lp2e1ac4c320r72,lp2e1ac4c320r73,lp2e1ac4c320r74,lp2e1ac4c320r75],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r35,lp2e1ac4c320r76,lp2e1ac4c320r61,lp2e1ac4c320r77,lp2e1ac4c320r78,lp2e1ac4c320r79,lp2e1ac4c320r80,lp2e1ac4c320r81],[14,6,2,2,12,6,-6,1,6,16]⟩]
private theorem lp2e1ac4c320k7:FQ.allOk 9 lp2e1ac4c320c7=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c8:List FQ.C:=[⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r85,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r88,lp2e1ac4c320r89,lp2e1ac4c320r90,lp2e1ac4c320r91,lp2e1ac4c320r92,lp2e1ac4c320r93,lp2e1ac4c320r94,lp2e1ac4c320r95,lp2e1ac4c320r96],[6,45852495780,14495870307,34902652792,16000,180000000600,10178839602,15964268682,49398649099,48000,102214195307,77785804693,28387219594,11933361054,10123892814,1679324406,4476193230]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r88,lp2e1ac4c320r89,lp2e1ac4c320r90,lp2e1ac4c320r91,lp2e1ac4c320r92,lp2e1ac4c320r93,lp2e1ac4c320r94,lp2e1ac4c320r95,lp2e1ac4c320r97,lp2e1ac4c320r98],[6,45852495780,14495870307,34902652792,16000,10178839602,15964268682,49398649099,48000,102214195307,77785804693,28387219594,11933361054,10123892814,1679324406,180000000600,4476193230]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r25,lp2e1ac4c320r100,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r86,lp2e1ac4c320r101,lp2e1ac4c320r102,lp2e1ac4c320r103,lp2e1ac4c320r104,lp2e1ac4c320r105,lp2e1ac4c320r106,lp2e1ac4c320r107,lp2e1ac4c320r108,lp2e1ac4c320r109],[2,15284165260,3977787018,38903360538,9462433198,11634212264,60000000200,3392946534,34731208599,559774802,-1679320406,3374630938,1492064410,29409785705,60000000000,9462417198,51857224462]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r110,lp2e1ac4c320r102,lp2e1ac4c320r104,lp2e1ac4c320r105,lp2e1ac4c320r108,lp2e1ac4c320r111,lp2e1ac4c320r112,lp2e1ac4c320r113,lp2e1ac4c320r114],[2,15284165260,3977787018,48365793736,11634212264,60000000200,3392946534,5321422894,13320679594,559774802,3374630938,1492064410,104193633797,51857224462,34731216599,69462417198,60000000000]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r86,lp2e1ac4c320r101,lp2e1ac4c320r102,lp2e1ac4c320r103,lp2e1ac4c320r104,lp2e1ac4c320r105,lp2e1ac4c320r106,lp2e1ac4c320r107,lp2e1ac4c320r115,lp2e1ac4c320r116,lp2e1ac4c320r109],[2,15284165260,3977787018,48365793736,11634212264,60000000200,3392946534,34731208599,559774802,-1679320406,3374630938,1492064410,29409785705,60000000000,16000,9462433198,42394791264]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r117,lp2e1ac4c320r110,lp2e1ac4c320r102,lp2e1ac4c320r104,lp2e1ac4c320r105,lp2e1ac4c320r116,lp2e1ac4c320r111,lp2e1ac4c320r113,lp2e1ac4c320r114],[1,7642082630,1988893509,24182888868,5817106132,30000000100,1696473267,2660711447,8000,6660339797,279887401,1687315469,746032205,34731208599,-8802612368,34731208599,30000000000]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r25,lp2e1ac4c320r100,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r86,lp2e1ac4c320r92,lp2e1ac4c320r102,lp2e1ac4c320r103,lp2e1ac4c320r104,lp2e1ac4c320r105,lp2e1ac4c320r118,lp2e1ac4c320r109,lp2e1ac4c320r113,lp2e1ac4c320r107],[1,7642082630,1988893509,19451680269,8000,5817106132,30000000100,1696473267,4731208599,279887401,-839660203,1687315469,746032205,2660711447,25928612231,34731208599,30000000000]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r121,lp2e1ac4c320r102,lp2e1ac4c320r104,lp2e1ac4c320r105,lp2e1ac4c320r109,lp2e1ac4c320r107,lp2e1ac4c320r108,lp2e1ac4c320r122],[1,7642082630,1988893509,3358640812,16093039457,5817106132,30000000100,1696473267,21319928294,8089857411,279887401,1687315469,746032205,25928612231,26641359188,8089849411,2660711447]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r119,lp2e1ac4c320r30,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r124,lp2e1ac4c320r121,lp2e1ac4c320r125,lp2e1ac4c320r92,lp2e1ac4c320r110,lp2e1ac4c320r102,lp2e1ac4c320r97,lp2e1ac4c320r98],[1,7642082630,1988893509,1687315469,19451680269,5817106132,1696473267,14029485205,2660711447,15380292500,8000,10548319731,34731208599,6660339797,279887401,30000000100,746032205]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r119,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r124,lp2e1ac4c320r121,lp2e1ac4c320r125,lp2e1ac4c320r92,lp2e1ac4c320r102,lp2e1ac4c320r126,lp2e1ac4c320r127],[1,7642082630,1988893509,1687315469,19451680269,5817106132,30000000100,1696473267,14029485205,2660711447,15380292500,8000,10548319731,34731208599,279887401,6660339797,746032205]⟩]
private theorem lp2e1ac4c320k8:FQ.allOk 16 lp2e1ac4c320c8=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c9:List FQ.C:=[⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r130,lp2e1ac4c320r131,lp2e1ac4c320r91,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r135,lp2e1ac4c320r105],[4,30568330520,7955574036,6749261876,136589388807,504615381429,112579791595,39194127293,23268424528,120000000400,4125181621,17428738856,30015751679,209144898272,-39588686311,1119549604,2660711447,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r130,lp2e1ac4c320r131,lp2e1ac4c320r91,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r135,lp2e1ac4c320r97,lp2e1ac4c320r98],[4,30568330520,7955574036,6749261876,136589388807,504615381429,112579791595,39194127293,23268424528,4125181621,17428738856,30015751679,209144898272,-39588686311,1119549604,2660711447,120000000400,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r131,lp2e1ac4c320r91,lp2e1ac4c320r132,lp2e1ac4c320r136,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r137,lp2e1ac4c320r135,lp2e1ac4c320r105],[12,91704991560,23866722108,20247785628,436596552638,1687162595091,436743733689,69805273584,360000001200,89442262518,34313186112,701746786716,12346133502,-135266785417,3358648812,4125181621,7982134341,8952386460]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r131,lp2e1ac4c320r91,lp2e1ac4c320r132,lp2e1ac4c320r136,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r137,lp2e1ac4c320r135,lp2e1ac4c320r97,lp2e1ac4c320r98],[12,91704991560,23866722108,20247785628,436596552638,1687162595091,436743733689,69805273584,89442262518,34313186112,701746786716,12346133502,-135266785417,3358648812,4125181621,7982134341,360000001200,8952386460]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r137,lp2e1ac4c320r106,lp2e1ac4c320r140,lp2e1ac4c320r105],[4,30568330520,7955574036,6749261876,111705076732,177795251152,23268424528,120000000400,101788428020,71065903716,69462417198,37624274504,-61280325499,1119549604,2261964356,58819571410,135717893360,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r138,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r137,lp2e1ac4c320r106,lp2e1ac4c320r140,lp2e1ac4c320r97,lp2e1ac4c320r98],[4,30568330520,7955574036,6749261876,111705076732,177795251152,23268424528,101788428020,71065903716,69462417198,37624274504,-61280325499,1119549604,2261964356,58819571410,135717893360,120000000400,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r141,lp2e1ac4c320r142,lp2e1ac4c320r105,lp2e1ac4c320r143],[8,61136661040,15911148072,13498523752,55904737186,463390836951,46536849056,240000000800,138924834396,13089572926,192980961734,-77321347878,2239099208,117639142820,107086343173,6785893068,5968257640,282031617026]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r144],[4,30568330520,7955574036,6749261876,253224150740,383140863452,147560594976,3206973036,23268424528,120000000400,33929465340,69462417198,203576824040,-38660673939,1119549604,58819571410,2984128820,3392946534]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r145,lp2e1ac4c320r146],[4,30568330520,7955574036,6749261876,9916664712,113631113636,86783781076,23268424528,120000000400,67858946680,18211603980,69462417198,-38660673939,1119549604,58819571410,2984128820,1696474067,1696472467]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r141,lp2e1ac4c320r105,lp2e1ac4c320r147],[4,30568330520,7955574036,6749261876,151435754720,247423002092,147560594976,20171705706,23268424528,120000000400,69462417198,101788428020,-38660673939,1119549604,58819571410,50894198010,2984128820,3392946534]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r148],[4,30568330520,7955574036,6749261876,60957180480,179564071412,147560594976,71065903716,23268424528,120000000400,22619643560,69462417198,67858962680,-38660673939,1119549604,58819571410,2984128820,565491089]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r149],[8,61136661040,15911148072,13498523752,167153648080,449606717064,295121189952,142131807432,46536849056,240000000800,22619643560,138924834396,180957212480,-77321347878,2239099208,117639142820,5968257640,565491089]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r142,lp2e1ac4c320r97,lp2e1ac4c320r98],[4,30568330520,7955574036,6749261876,100541556710,383140863452,147560594976,3206973036,23268424528,33929465340,69462417198,203576824040,-38660673939,1119549604,58819571410,3392946534,120000000400,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r91,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r150,lp2e1ac4c320r105,lp2e1ac4c320r151,lp2e1ac4c320r143],[8,61136661040,15911148072,13498523752,2792617565,440448999534,46536849056,240000000800,30088378418,23685435232,108836455978,-77321347878,2239099208,8802686842,5089420601,5968257640,1696472467,169647342700]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r91,lp2e1ac4c320r132,lp2e1ac4c320r152,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r144],[4,30568330520,7955574036,6749261876,209214313990,23268424528,120000000400,33929465340,66255444162,147560594976,3206973036,8799419278,194777404762,-38660673939,1119549604,55612598374,2984128820,3392946534]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r145,lp2e1ac4c320r146],[4,30568330520,7955574036,6749261876,95419509656,9916664712,104995385056,23268424528,120000000400,67858946680,69462417198,113631113636,-38660673939,1119549604,58819571410,2984128820,1696474067,1696472467]⟩]
private theorem lp2e1ac4c320k9:FQ.allOk 17 lp2e1ac4c320c9=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c10:List FQ.C:=[⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r150,lp2e1ac4c320r105,lp2e1ac4c320r147],[4,30568330520,7955574036,6749261876,154796122001,145634606072,104995369056,23268424528,120000000400,69462417198,113631129636,67858962680,-38660673939,1119549604,58819571410,1696473267,2984128820,1696473267]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r148],[4,30568330520,7955574036,6749261876,208517775456,179564071412,71065903716,23268424528,120000000400,22619643560,69462417198,147560594976,67858962680,-38660673939,1119549604,58819571410,2984128820,565491089]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r149],[8,61136661040,15911148072,13498523752,462274838032,449606717064,142131807432,46536849056,240000000800,22619643560,138924834396,295121189952,180957212480,-77321347878,2239099208,117639142820,5968257640,565491089]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r91,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r153,lp2e1ac4c320r154,lp2e1ac4c320r143],[4,30568330520,7955574036,6749261876,10759537004,45772166956,211742137432,23268424528,120000000400,40491276214,28971140984,-38660673939,1119549604,29848430426,2984128820,1696474067,1696472467,67858946680]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r146],[4,30568330520,7955574036,6749261876,49647358700,179564071412,147560594976,71065903716,23268424528,120000000400,33929465340,69462417198,67858962680,-38660673939,1119549604,58819571410,2984128820,3392946534]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r152,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r150,lp2e1ac4c320r105,lp2e1ac4c320r147],[4,30568330520,7955574036,6749261876,9916680712,86937159321,104995369056,23268424528,120000000400,69462417198,26693970315,67858962680,-38660673939,1119549604,58819571410,1696473267,2984128820,1696473267]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r152,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r150,lp2e1ac4c320r105,lp2e1ac4c320r155],[4,30568330520,7955574036,6749261876,63304621342,113631129636,104995369056,23268424528,120000000400,69462417198,26693970315,41164992365,-38660673939,1119549604,58819571410,1696473267,2984128820,1696473267]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r91,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r150,lp2e1ac4c320r105,lp2e1ac4c320r156,lp2e1ac4c320r143],[24,183409983120,47733444216,40495571256,135613287720,1219558650582,139610547168,720000002400,259912381954,172949163356,156862121234,-231964043634,6717297624,196055307226,10178844402,17904772920,1696472467,373224230740]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r144],[4,30568330520,7955574036,6749261876,400784745716,383140863452,3206973036,23268424528,120000000400,33929465340,69462417198,147560594976,203576824040,-38660673939,1119549604,58819571410,2984128820,3392946534]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r150,lp2e1ac4c320r105,lp2e1ac4c320r147],[4,30568330520,7955574036,6749261876,41164992365,145634606072,113631129636,104995369056,23268424528,120000000400,69462417198,67858962680,-38660673939,1119549604,58819571410,1696473267,2984128820,1696473267]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r91,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r150,lp2e1ac4c320r105,lp2e1ac4c320r157,lp2e1ac4c320r143],[56,427956627280,111378036504,94489666264,180713207320,2896531025368,325757943392,1680000005600,566877866996,460097130064,405595973776,-541249435146,15673694456,417878025964,27143581872,41777803480,1696472467,882166354840]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r138,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r137,lp2e1ac4c320r106,lp2e1ac4c320r150,lp2e1ac4c320r97,lp2e1ac4c320r98],[36,275114974680,71600166324,60743356884,191038330428,1124468370744,102464682884,209415820752,508942172100,944282130640,625161754782,-314016616111,10075946436,6785889868,529376142690,20357684004,1080000003600,26857159380]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r141,lp2e1ac4c320r158,lp2e1ac4c320r105],[4,30568330520,7955574036,6749261876,247423002092,147560594976,18924866396,23268424528,120000000400,1246839310,69462417198,101788428020,-38660673939,1119549604,58819571410,50894198010,3392946534,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r141,lp2e1ac4c320r158,lp2e1ac4c320r97,lp2e1ac4c320r98],[4,30568330520,7955574036,6749261876,247423002092,147560594976,18924866396,23268424528,1246839310,69462417198,101788428020,-38660673939,1119549604,58819571410,50894198010,3392946534,120000000400,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r91,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r159,lp2e1ac4c320r105,lp2e1ac4c320r151,lp2e1ac4c320r143],[80,611366610400,159111480720,134985237520,1146252297545,5197509879530,465368490560,2400000008000,620194963730,769053380230,662602591720,-773213478780,22390992080,407338047970,28407782409,59682576400,39451148271,2667134075430]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r159,lp2e1ac4c320r105,lp2e1ac4c320r147],[44,336251635720,87511314396,74241880636,2627335272526,2416287834952,781724940876,255952669808,1320000004400,764086589178,1521378148716,1017884312200,-425267413329,12315045644,647015285510,10178839602,32825417020,27143572272]⟩]
private theorem lp2e1ac4c320k10:FQ.allOk 17 lp2e1ac4c320c10=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c11:List FQ.C:=[⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r91,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r159,lp2e1ac4c320r105,lp2e1ac4c320r154,lp2e1ac4c320r143],[8,61136661040,15911148072,13498523752,70651556245,457413756204,46536849056,240000000800,80982552428,20892777667,57942281968,-77321347878,2239099208,59696860852,1696474067,5968257640,5089419001,186612115370]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r132,lp2e1ac4c320r152,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r144],[4,30568330520,7955574036,6749261876,209214313990,3206973036,23268424528,120000000400,33929465340,69462417198,147560594976,12006392314,191570431726,-38660673939,1119549604,58819571410,2984128820,3392946534]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r152,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r146],[4,30568330520,7955574036,6749261876,43846146052,129348990996,71065903716,23268424528,120000000400,33929465340,69462417198,18211603980,67858962680,-38660673939,1119549604,58819571410,2984128820,3392946534]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r152,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r159,lp2e1ac4c320r105,lp2e1ac4c320r147],[44,336251635720,87511314396,74241880636,88072811610,380519210552,1521378148716,781724940876,255952669808,1320000004400,764086589178,1017884312200,-425267413329,12315045644,647015285510,10178839602,32825417020,27143572272]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r152,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r148],[4,30568330520,7955574036,6749261876,43846146052,140658812776,71065903716,23268424528,120000000400,22619643560,69462417198,6901782200,67858962680,-38660673939,1119549604,58819571410,2984128820,565491089]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r152,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r159,lp2e1ac4c320r105,lp2e1ac4c320r155],[44,336251635720,87511314396,74241880636,88072811610,380519210552,1521378148716,781724940876,255952669808,1320000004400,764086589178,1017884312200,-425267413329,12315045644,647015285510,10178839602,32825417020,27143572272]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r91,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r159,lp2e1ac4c320r105,lp2e1ac4c320r156,lp2e1ac4c320r143],[48,366819966240,95466888432,80991142512,576591907500,2591799967194,279221094336,1440000004800,536789504578,74462475992,296759501798,-463928087268,13434595248,409075355122,10178844402,35809545840,5089419001,1017884312200]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r91,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r159,lp2e1ac4c320r105,lp2e1ac4c320r157,lp2e1ac4c320r143],[104,794776593520,206844924936,175480808776,994811516200,5844590450632,604979037728,3120000010400,1052773181564,195264824656,753249665584,-1005177522414,29108289704,776059191076,27143581872,77587349320,5089419001,2375063309800]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r105,lp2e1ac4c320r145,lp2e1ac4c320r146],[4,30568330520,7955574036,6749261876,9916664712,95419509656,104995385056,23268424528,120000000400,67858946680,69462417198,18211603980,-38660673939,1119549604,58819571410,2984128820,1696474067,1696472467]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r159,lp2e1ac4c320r105,lp2e1ac4c320r147],[44,336251635720,87511314396,74241880636,1105957123810,2416287834952,1521378148716,781724940876,255952669808,1320000004400,764086589178,1017884312200,-425267413329,12315045644,647015285510,10178839602,32825417020,27143572272]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r137,lp2e1ac4c320r106,lp2e1ac4c320r159,lp2e1ac4c320r97,lp2e1ac4c320r98],[60,458524957800,119333610540,101238928140,1064845630860,1024139164760,1065988555740,349026367920,1323249580260,1041936257970,1596423199960,-478121729065,16793244060,20357676004,882293571150,20357684004,1800000006000,44761932300]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r91,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r160,lp2e1ac4c320r105,lp2e1ac4c320r151,lp2e1ac4c320r143],[20,152841652600,39777870180,33746309380,156360738345,1417743229920,116342122640,600000002000,84029284910,263282801080,70958039900,-193303369695,5597748020,30815055970,9469260803,14920644100,7495471867,737802974880]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r160,lp2e1ac4c320r105,lp2e1ac4c320r147],[20,152841652600,39777870180,33746309380,1265957857435,1237115010460,355329518580,116342122640,600000002000,347312085990,737802974880,508942140100,-193303369695,5597748020,294097857050,5089419801,14920644100,11875312869]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r91,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r160,lp2e1ac4c320r105,lp2e1ac4c320r154,lp2e1ac4c320r143],[12,91704991560,23866722108,20247785628,84771408530,737014856316,69805273584,360000001200,121473828642,52545092338,86913422952,-115982021817,3358648812,89545291278,3392948134,8952386460,6785891468,305365284060]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r160,lp2e1ac4c320r105,lp2e1ac4c320r147],[20,152841652600,39777870180,33746309380,528154882555,1237115010460,737802974880,355329518580,116342122640,600000002000,347312085990,508942140100,-193303369695,5597748020,294097857050,5089419801,14920644100,11875312869]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r160,lp2e1ac4c320r105,lp2e1ac4c320r155],[20,152841652600,39777870180,33746309380,528154882555,1237115010460,737802974880,355329518580,116342122640,600000002000,347312085990,508942140100,-193303369695,5597748020,294097857050,5089419801,14920644100,11875312869]⟩]
private theorem lp2e1ac4c320k11:FQ.allOk 17 lp2e1ac4c320c11=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c12:List FQ.C:=[⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r91,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r160,lp2e1ac4c320r105,lp2e1ac4c320r156,lp2e1ac4c320r143],[36,275114974680,71600166324,60743356884,356102597610,2109256196928,209415820752,1080000003600,398350943266,123705819674,226810811516,-347946065451,10075946436,302565331174,10178844402,26857159380,3392945734,848236937500]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r91,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r106,lp2e1ac4c320r160,lp2e1ac4c320r105,lp2e1ac4c320r157,lp2e1ac4c320r143],[40,305683305200,79555740360,67492618760,293881180880,2456716187720,232684245280,1200000004000,404912762140,163840488680,289711409840,-386606739390,11195496040,298484304260,13571790936,29841288200,1696472867,1017884280200]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r133,lp2e1ac4c320r134,lp2e1ac4c320r137,lp2e1ac4c320r106,lp2e1ac4c320r160,lp2e1ac4c320r97,lp2e1ac4c320r98],[12,91704991560,23866722108,20247785628,233326810176,226881990623,213197711148,69805273584,305365284060,208387251594,317588166325,-99017293147,3358648812,3392945734,176458714230,5089421001,360000001200,8952386460]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r130,lp2e1ac4c320r88,lp2e1ac4c320r91,lp2e1ac4c320r136,lp2e1ac4c320r152,lp2e1ac4c320r161,lp2e1ac4c320r162,lp2e1ac4c320r135,lp2e1ac4c320r98],[4,30568330520,7955574036,6749261876,214007864959,112579791595,1496095540,23268424528,120000000400,4125181621,92824802362,102571261144,17428738856,174287420560,-39588686311,1119549604,2660711447,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r88,lp2e1ac4c320r125,lp2e1ac4c320r91,lp2e1ac4c320r136,lp2e1ac4c320r152,lp2e1ac4c320r161,lp2e1ac4c320r162,lp2e1ac4c320r137,lp2e1ac4c320r135,lp2e1ac4c320r98],[12,91704991560,23866722108,20247785628,551995809213,350478024647,69805273584,360000001200,89442262518,86265709042,213197711148,101788396020,522862261680,-135266785417,3358648812,4125181621,7982134341,8952386460]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r161,lp2e1ac4c320r162,lp2e1ac4c320r137,lp2e1ac4c320r106,lp2e1ac4c320r140,lp2e1ac4c320r98],[4,30568330520,7955574036,6749261876,111705076732,177795251152,23268424528,120000000400,101788428020,71065903716,69462417198,37624274504,-61280325499,1119549604,2261964356,58819571410,135717893360,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r161,lp2e1ac4c320r162,lp2e1ac4c320r106,lp2e1ac4c320r142,lp2e1ac4c320r98],[4,30568330520,7955574036,6749261876,100541556710,383140863452,147560594976,3206973036,23268424528,120000000400,33929465340,69462417198,203576824040,-38660673939,1119549604,58819571410,3392946534,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r161,lp2e1ac4c320r162,lp2e1ac4c320r137,lp2e1ac4c320r106,lp2e1ac4c320r150,lp2e1ac4c320r98],[36,275114974680,71600166324,60743356884,191038330428,1124468370744,102464682884,209415820752,1080000003600,508942172100,944282130640,625161754782,-314016616111,10075946436,6785889868,529376142690,20357684004,26857159380]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r161,lp2e1ac4c320r162,lp2e1ac4c320r106,lp2e1ac4c320r141,lp2e1ac4c320r158,lp2e1ac4c320r98],[4,30568330520,7955574036,6749261876,247423002092,147560594976,18924866396,23268424528,120000000400,1246839310,69462417198,101788428020,-38660673939,1119549604,58819571410,50894198010,3392946534,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r161,lp2e1ac4c320r162,lp2e1ac4c320r137,lp2e1ac4c320r106,lp2e1ac4c320r159,lp2e1ac4c320r98],[60,458524957800,119333610540,101238928140,1064845630860,1024139164760,1065988555740,349026367920,1800000006000,1323249580260,1041936257970,1596423199960,-478121729065,16793244060,20357676004,882293571150,20357684004,44761932300]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r161,lp2e1ac4c320r162,lp2e1ac4c320r137,lp2e1ac4c320r106,lp2e1ac4c320r160,lp2e1ac4c320r98],[12,91704991560,23866722108,20247785628,233326810176,226881990623,213197711148,69805273584,360000001200,305365284060,208387251594,317588166325,-99017293147,3358648812,3392945734,176458714230,5089421001,8952386460]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r130,lp2e1ac4c320r88,lp2e1ac4c320r131,lp2e1ac4c320r125,lp2e1ac4c320r91,lp2e1ac4c320r152,lp2e1ac4c320r163,lp2e1ac4c320r164,lp2e1ac4c320r135,lp2e1ac4c320r98],[4,30568330520,7955574036,6749261876,164713839471,79218409423,23268424528,120000000400,4125181621,78388254586,17428738856,33361382172,69209878972,209144898272,39588686311,1119549604,2660711447,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r131,lp2e1ac4c320r125,lp2e1ac4c320r91,lp2e1ac4c320r136,lp2e1ac4c320r152,lp2e1ac4c320r163,lp2e1ac4c320r164,lp2e1ac4c320r137,lp2e1ac4c320r135,lp2e1ac4c320r98],[12,91704991560,23866722108,20247785628,283669021659,171593499611,69805273584,360000001200,89442262518,265150234078,34313186112,12346133502,701746786716,135266785417,3358648812,4125181621,7982134341,8952386460]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r163,lp2e1ac4c320r164,lp2e1ac4c320r137,lp2e1ac4c320r106,lp2e1ac4c320r140,lp2e1ac4c320r98],[4,30568330520,7955574036,6749261876,111705076732,177795251152,23268424528,120000000400,101788428020,71065903716,69462417198,37624274504,61280325499,1119549604,2261964356,58819571410,135717893360,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r128,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r163,lp2e1ac4c320r164,lp2e1ac4c320r106,lp2e1ac4c320r142,lp2e1ac4c320r98],[4,30568330520,7955574036,6749261876,100541556710,383140863452,147560594976,3206973036,23268424528,120000000400,33929465340,69462417198,203576824040,38660673939,1119549604,58819571410,3392946534,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r163,lp2e1ac4c320r164,lp2e1ac4c320r137,lp2e1ac4c320r106,lp2e1ac4c320r150,lp2e1ac4c320r98],[36,275114974680,71600166324,60743356884,191038330428,1124468370744,102464682884,209415820752,1080000003600,508942172100,944282130640,625161754782,314016616111,10075946436,6785889868,529376142690,20357684004,26857159380]⟩]
private theorem lp2e1ac4c320k12:FQ.allOk 17 lp2e1ac4c320c12=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c13:List FQ.C:=[⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r132,lp2e1ac4c320r163,lp2e1ac4c320r164,lp2e1ac4c320r106,lp2e1ac4c320r141,lp2e1ac4c320r158,lp2e1ac4c320r98],[4,30568330520,7955574036,6749261876,247423002092,147560594976,18924866396,23268424528,120000000400,1246839310,69462417198,101788428020,38660673939,1119549604,58819571410,50894198010,3392946534,2984128820]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r163,lp2e1ac4c320r164,lp2e1ac4c320r137,lp2e1ac4c320r106,lp2e1ac4c320r159,lp2e1ac4c320r98],[60,458524957800,119333610540,101238928140,1064845630860,1024139164760,1065988555740,349026367920,1800000006000,1323249580260,1041936257970,1596423199960,478121729065,16793244060,20357676004,882293571150,20357684004,44761932300]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r123,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r70,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r138,lp2e1ac4c320r101,lp2e1ac4c320r125,lp2e1ac4c320r163,lp2e1ac4c320r164,lp2e1ac4c320r137,lp2e1ac4c320r106,lp2e1ac4c320r160,lp2e1ac4c320r98],[12,91704991560,23866722108,20247785628,233326810176,226881990623,213197711148,69805273584,360000001200,305365284060,208387251594,317588166325,99017293147,3358648812,3392945734,176458714230,5089421001,8952386460]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r121,lp2e1ac4c320r110,lp2e1ac4c320r102,lp2e1ac4c320r104,lp2e1ac4c320r105,lp2e1ac4c320r109,lp2e1ac4c320r135,lp2e1ac4c320r165,lp2e1ac4c320r166,lp2e1ac4c320r107,lp2e1ac4c320r167],[4,30568330520,7955574036,82863561624,15300838656,23268424528,120000000400,407153616080,25839615929,1119549604,6749261876,2984128820,103714448924,6785893068,336087712364,33929465340,3206973036,16500726484]⟩,⟨[lp2e1ac4c320r82,lp2e1ac4c320r83,lp2e1ac4c320r99,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r85,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r92,lp2e1ac4c320r102,lp2e1ac4c320r103,lp2e1ac4c320r104,lp2e1ac4c320r105,lp2e1ac4c320r109,lp2e1ac4c320r135,lp2e1ac4c320r166,lp2e1ac4c320r107,lp2e1ac4c320r115],[16,122273322080,31822296144,343155421668,93073698112,480000001600,16500726484,449270879704,554627526044,4478198416,-131006013,26997047504,11936515280,414857795696,10642845788,53214228940,426785771060,638570875280]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r100,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r170,lp2e1ac4c320r171,lp2e1ac4c320r106,lp2e1ac4c320r172,lp2e1ac4c320r173,lp2e1ac4c320r174,lp2e1ac4c320r175],[4,30568330520,7955574036,6749261876,119999980000,289083305180,392797754104,135717893360,23268424528,120000000400,83034203334,2261964356,1119549604,126678502090,3206973036,2984128820,100493990424,3219972369]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r97,lp2e1ac4c320r170,lp2e1ac4c320r171,lp2e1ac4c320r106,lp2e1ac4c320r172,lp2e1ac4c320r173,lp2e1ac4c320r176,lp2e1ac4c320r177],[4,30568330520,7955574036,6749261876,119999980000,289083305180,392797754104,23268424528,120000000400,83034203334,170941796296,2261964356,1119549604,126678502090,138924866396,2984128820,135717893360,30709500971]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r100,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r178,lp2e1ac4c320r171,lp2e1ac4c320r106,lp2e1ac4c320r172,lp2e1ac4c320r173,lp2e1ac4c320r179,lp2e1ac4c320r180,lp2e1ac4c320r109,lp2e1ac4c320r175],[4,7955574036,6749261876,119999980000,42193278924,100755063408,23268424528,120000000400,69462417198,30568330520,1119549604,58819571410,38169802988,2984128820,6785893068,100755031408,61521170000,17098908441]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r100,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r178,lp2e1ac4c320r97,lp2e1ac4c320r171,lp2e1ac4c320r106,lp2e1ac4c320r172,lp2e1ac4c320r173,lp2e1ac4c320r179,lp2e1ac4c320r109,lp2e1ac4c320r177],[4,7955574036,6749261876,119999980000,42193278924,32000,23268424528,120000000400,69462417198,30568330520,201510062816,1119549604,58819571410,138924834396,2984128820,6785893068,61521170000,8089849411]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r124,lp2e1ac4c320r178,lp2e1ac4c320r97,lp2e1ac4c320r133,lp2e1ac4c320r181,lp2e1ac4c320r172,lp2e1ac4c320r95,lp2e1ac4c320r182],[12,23866722108,359999940000,126579868772,69805305584,32000,360000001200,20357679204,168354078460,31928537364,184563350000,91704991560,604530252448,-14193609797,3358648812,416774535188,20247785628,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r124,lp2e1ac4c320r133,lp2e1ac4c320r181,lp2e1ac4c320r172,lp2e1ac4c320r183,lp2e1ac4c320r184,lp2e1ac4c320r182],[12,23866722108,20247785628,359999940000,126579868772,69805305584,32000,360000001200,20357679204,168354078460,31928537364,184563350000,-14193609797,3358648812,416774535188,604530252448,-91704991560,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r124,lp2e1ac4c320r133,lp2e1ac4c320r181,lp2e1ac4c320r172,lp2e1ac4c320r185,lp2e1ac4c320r186,lp2e1ac4c320r182],[12,23866722108,20247785628,359999940000,126579868772,69805305584,32000,360000001200,20357679204,168354078460,31928537364,184563350000,-14193609797,3358648812,416774535188,-573961921928,30568330520,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r124,lp2e1ac4c320r133,lp2e1ac4c320r181,lp2e1ac4c320r172,lp2e1ac4c320r187,lp2e1ac4c320r188,lp2e1ac4c320r182],[12,23866722108,20247785628,359999940000,126579868772,69805305584,32000,360000001200,20357679204,168354078460,31928537364,184563350000,-14193609797,3358648812,416774535188,512825260888,91704991560,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r124,lp2e1ac4c320r178,lp2e1ac4c320r97,lp2e1ac4c320r189,lp2e1ac4c320r190,lp2e1ac4c320r94,lp2e1ac4c320r182,lp2e1ac4c320r172],[12,20247785628,359999940000,126579868772,69805305584,32000,360000001200,20357679204,168354078460,31928537364,184563350000,91704991560,604530252448,24269556233,3358648812,23866722108,8952386460,416774535188]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r169,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r191,lp2e1ac4c320r192,lp2e1ac4c320r193,lp2e1ac4c320r189,lp2e1ac4c320r190,lp2e1ac4c320r94,lp2e1ac4c320r182,lp2e1ac4c320r109,lp2e1ac4c320r113,lp2e1ac4c320r174],[4,30568330520,6749261876,96731555472,23268432528,120000000400,6785893068,10642845788,8000,18924870396,119999972000,8089853411,1119549604,7955574036,2984128820,103714416924,138924834396,87983066100]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r70,lp2e1ac4c320r100,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r90,lp2e1ac4c320r194,lp2e1ac4c320r174,lp2e1ac4c320r195,lp2e1ac4c320r196,lp2e1ac4c320r197,lp2e1ac4c320r198,lp2e1ac4c320r109,lp2e1ac4c320r106],[2,15284165260,9462427198,16000,11634212264,60000000200,3392946534,11634212264,10548319731,48365777736,-9462401198,53453968248,3977787018,3374630938,559774802,1492064410,51857224462,5226896837]⟩]
private theorem lp2e1ac4c320k13:FQ.allOk 17 lp2e1ac4c320c13=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c14:List FQ.C:=[⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r194,lp2e1ac4c320r174,lp2e1ac4c320r195,lp2e1ac4c320r196,lp2e1ac4c320r197,lp2e1ac4c320r198,lp2e1ac4c320r111,lp2e1ac4c320r113,lp2e1ac4c320r199],[3,22926247890,89999985000,72548666604,17451326396,8000,90000000300,5089419801,7982134341,-14193609797,80180952372,5966680527,5061946407,839662203,2238096615,77785804693,104193625797,104193633797]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r174,lp2e1ac4c320r200,lp2e1ac4c320r95,lp2e1ac4c320r201,lp2e1ac4c320r202,lp2e1ac4c320r113,lp2e1ac4c320r109,lp2e1ac4c320r203],[12,91704991560,23866722108,359999940000,290194666416,69805305584,32000,360000001200,20357679204,31928537364,320723809488,-14193609797,20247785628,3358648812,8952386460,416774503188,311143218772,416774535188]⟩]
private theorem lp2e1ac4c320k14:FQ.allOk 17 lp2e1ac4c320c14=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c15:List FQ.C:=[⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r204,lp2e1ac4c320r100,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r205,lp2e1ac4c320r101,lp2e1ac4c320r178,lp2e1ac4c320r171,lp2e1ac4c320r106,lp2e1ac4c320r172,lp2e1ac4c320r173,lp2e1ac4c320r180,lp2e1ac4c320r175],[4,7955574036,6749261876,113214086932,203128659652,306843108576,6785893068,155042207952,23268424528,120000000400,6785893068,69462417198,30568330520,1119549604,58819571410,38169802988,2984128820,73611459136,17098908441]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r204,lp2e1ac4c320r100,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r205,lp2e1ac4c320r101,lp2e1ac4c320r178,lp2e1ac4c320r97,lp2e1ac4c320r171,lp2e1ac4c320r106,lp2e1ac4c320r172,lp2e1ac4c320r173,lp2e1ac4c320r177],[4,7955574036,6749261876,113214086932,203128659652,306843108576,6785893068,81430748816,23268424528,120000000400,6785893068,69462417198,30568330520,147222918272,1119549604,58819571410,111781262124,2984128820,1303956343]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r204,lp2e1ac4c320r100,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r205,lp2e1ac4c320r101,lp2e1ac4c320r171,lp2e1ac4c320r106,lp2e1ac4c320r173,lp2e1ac4c320r174,lp2e1ac4c320r206,lp2e1ac4c320r175],[4,30568330520,7955574036,6749261876,85268771401,1292995965361,1396710414285,34731208599,416774535188,23268424528,120000000400,34731208599,69462417198,1119549604,58819571410,2984128820,106907936496,27945315531,26641359188]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r204,lp2e1ac4c320r100,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r205,lp2e1ac4c320r101,lp2e1ac4c320r170,lp2e1ac4c320r171,lp2e1ac4c320r106,lp2e1ac4c320r172,lp2e1ac4c320r173,lp2e1ac4c320r207,lp2e1ac4c320r184],[8,15911148072,13498523752,230340042893,455807660338,663236558186,9659917107,194156449864,46536849056,240000000800,9659917107,146748572454,1303956343,2239099208,156757833110,160972619784,5968257640,-169266027616,-61136661040]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r204,lp2e1ac4c320r100,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r205,lp2e1ac4c320r101,lp2e1ac4c320r170,lp2e1ac4c320r171,lp2e1ac4c320r106,lp2e1ac4c320r172,lp2e1ac4c320r173,lp2e1ac4c320r185,lp2e1ac4c320r186],[24,47733444216,40495571256,691020128679,1367422981014,1989709674558,28979751321,582469349592,139610547168,720000002400,28979751321,440245717362,3911869029,6717297624,470273499330,482917859352,17904772920,-446661421808,61136661040]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r204,lp2e1ac4c320r100,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r205,lp2e1ac4c320r101,lp2e1ac4c320r170,lp2e1ac4c320r171,lp2e1ac4c320r106,lp2e1ac4c320r172,lp2e1ac4c320r173,lp2e1ac4c320r187,lp2e1ac4c320r188],[8,15911148072,13498523752,230340042893,455807660338,663236558186,9659917107,194156449864,46536849056,240000000800,9659917107,146748572454,1303956343,2239099208,156757833110,160972619784,5968257640,108129366576,61136661040]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r205,lp2e1ac4c320r121,lp2e1ac4c320r178,lp2e1ac4c320r97,lp2e1ac4c320r170,lp2e1ac4c320r171,lp2e1ac4c320r106,lp2e1ac4c320r172,lp2e1ac4c320r173,lp2e1ac4c320r111,lp2e1ac4c320r208,lp2e1ac4c320r113],[8,15911148072,13498523752,230340042893,663236558186,46536849056,240000000800,9659917107,194156449864,61136661040,169266027616,1303956343,2239099208,10009260656,160972619784,5968257640,-455807660338,-9659917107,99340695044]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r101,lp2e1ac4c320r178,lp2e1ac4c320r97,lp2e1ac4c320r209,lp2e1ac4c320r171,lp2e1ac4c320r106,lp2e1ac4c320r210,lp2e1ac4c320r173],[20,39777870180,33746309380,599999900000,66883242172,37127348964,416774535188,255267021036,138924898396,600000002000,33929465340,347312085990,152841652600,451851040496,29013162143,5597748020,294097857050,416774535188,14920644100]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r205,lp2e1ac4c320r120,lp2e1ac4c320r211,lp2e1ac4c320r121,lp2e1ac4c320r178,lp2e1ac4c320r97,lp2e1ac4c320r171,lp2e1ac4c320r212,lp2e1ac4c320r172,lp2e1ac4c320r173],[36,71600166324,60743356884,1007191175301,1533834709390,2394456105007,209415820752,1080000003600,9550084489,46201530229,104979322139,72808644699,873704024388,275114974680,1231121407752,10075946436,5321422894,959088930768,26857159380]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r211,lp2e1ac4c320r178,lp2e1ac4c320r97,lp2e1ac4c320r209,lp2e1ac4c320r171,lp2e1ac4c320r118,lp2e1ac4c320r210,lp2e1ac4c320r173],[20,39777870180,33746309380,599999900000,66883242172,268668739624,185233144528,255267021036,138924898396,600000002000,33929465340,231541390660,152841652600,451851040496,29013162143,5597748020,53214228940,416774535188,14920644100]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r211,lp2e1ac4c320r178,lp2e1ac4c320r97,lp2e1ac4c320r133,lp2e1ac4c320r181,lp2e1ac4c320r210,lp2e1ac4c320r95,lp2e1ac4c320r182],[20,39777870180,599999900000,66883242172,268668739624,185233144528,255267021036,138924898396,600000002000,33929465340,53214228940,231541390660,152841652600,451851040496,45806406203,5597748020,416774535188,33746309380,14920644100]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r211,lp2e1ac4c320r133,lp2e1ac4c320r181,lp2e1ac4c320r210,lp2e1ac4c320r183,lp2e1ac4c320r184,lp2e1ac4c320r182],[20,39777870180,33746309380,599999900000,66883242172,268668739624,185233144528,255267021036,138924898396,600000002000,33929465340,53214228940,231541390660,45806406203,5597748020,416774535188,451851040496,-152841652600,14920644100]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r211,lp2e1ac4c320r133,lp2e1ac4c320r181,lp2e1ac4c320r210,lp2e1ac4c320r185,lp2e1ac4c320r186,lp2e1ac4c320r182],[60,119333610540,101238928140,1799999700000,200649726516,806006218872,555699433584,765801063108,416774695188,1800000006000,101788396020,159642686820,694624171980,137419218609,16793244060,1250323605564,-1202711468888,152841652600,44761932300]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r211,lp2e1ac4c320r133,lp2e1ac4c320r181,lp2e1ac4c320r210,lp2e1ac4c320r187,lp2e1ac4c320r188,lp2e1ac4c320r182],[20,39777870180,33746309380,599999900000,66883242172,268668739624,185233144528,255267021036,138924898396,600000002000,33929465340,53214228940,231541390660,45806406203,5597748020,416774535188,299009387896,152841652600,14920644100]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r190,lp2e1ac4c320r161,lp2e1ac4c320r94,lp2e1ac4c320r182,lp2e1ac4c320r210,lp2e1ac4c320r113,lp2e1ac4c320r207,lp2e1ac4c320r184],[20,33746309380,599999900000,66883242172,37127348964,416774535188,255267021036,138924898396,600000002000,33929465340,53214228940,5597748020,29013162143,39777870180,14920644100,416774535188,694624171980,-451851040496,-152841652600]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r190,lp2e1ac4c320r161,lp2e1ac4c320r94,lp2e1ac4c320r182,lp2e1ac4c320r210,lp2e1ac4c320r113,lp2e1ac4c320r185,lp2e1ac4c320r186],[60,101238928140,1799999700000,200649726516,111382046892,1250323605564,765801063108,416774695188,1800000006000,101788396020,159642686820,16793244060,87039486429,119333610540,44761932300,1250323605564,2083872515940,-1202711468888,152841652600]⟩]
private theorem lp2e1ac4c320k15:FQ.allOk 18 lp2e1ac4c320c15=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c16:List FQ.C:=[⟨[lp2e1ac4c320r168,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r190,lp2e1ac4c320r161,lp2e1ac4c320r94,lp2e1ac4c320r182,lp2e1ac4c320r210,lp2e1ac4c320r113,lp2e1ac4c320r187,lp2e1ac4c320r188],[20,33746309380,599999900000,66883242172,37127348964,416774535188,255267021036,138924898396,600000002000,33929465340,53214228940,5597748020,29013162143,39777870180,14920644100,416774535188,694624171980,299009387896,152841652600]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r178,lp2e1ac4c320r97,lp2e1ac4c320r191,lp2e1ac4c320r190,lp2e1ac4c320r161,lp2e1ac4c320r94,lp2e1ac4c320r182,lp2e1ac4c320r210,lp2e1ac4c320r109,lp2e1ac4c320r118,lp2e1ac4c320r213],[28,47244833132,701074961604,121421518720,301803870092,840000002800,47501251476,972473840772,213978313640,577021497336,138924898396,7836847228,12833447321,55689018252,20888901740,555699369584,170301548884,74499920516,555699369584]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r178,lp2e1ac4c320r189,lp2e1ac4c320r190,lp2e1ac4c320r94,lp2e1ac4c320r182,lp2e1ac4c320r210,lp2e1ac4c320r111,lp2e1ac4c320r208,lp2e1ac4c320r113,lp2e1ac4c320r214],[12,20247785628,359999940000,175685257452,107975108572,38169834988,360000001200,20357679204,31928537364,91704991560,5184654739,3358648812,23866722108,8952386460,114509408964,158464006820,-114509408964,416774503188,225925520248]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r205,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r211,lp2e1ac4c320r178,lp2e1ac4c320r192,lp2e1ac4c320r193,lp2e1ac4c320r215,lp2e1ac4c320r190,lp2e1ac4c320r163,lp2e1ac4c320r182],[4,7955574036,6749261876,77772430784,16702541780,113631097636,23268424528,120000000400,6785893068,97281463616,10642845788,6785893068,30568330520,76339605976,35441656148,81430748816,1119549604,21661643547,2984128820]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r205,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r211,lp2e1ac4c320r178,lp2e1ac4c320r192,lp2e1ac4c320r193,lp2e1ac4c320r215,lp2e1ac4c320r216,lp2e1ac4c320r105,lp2e1ac4c320r182],[4,7955574036,6749261876,77772430784,16702541780,113631097636,23268424528,120000000400,6785893068,97281463616,10642845788,6785893068,30568330520,76339605976,35441656148,81430748816,18302994735,1119549604,2984128820]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r205,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r211,lp2e1ac4c320r178,lp2e1ac4c320r192,lp2e1ac4c320r193,lp2e1ac4c320r215,lp2e1ac4c320r217,lp2e1ac4c320r181,lp2e1ac4c320r182],[4,7955574036,6749261876,77772430784,16702541780,113631097636,23268424528,120000000400,6785893068,97281463616,10642845788,6785893068,30568330520,76339605976,35441656148,81430748816,18302994735,1119549604,2984128820]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r124,lp2e1ac4c320r97,lp2e1ac4c320r194,lp2e1ac4c320r94,lp2e1ac4c320r218,lp2e1ac4c320r219,lp2e1ac4c320r220,lp2e1ac4c320r221,lp2e1ac4c320r202],[6,45852495780,179999970000,63289934386,34902652792,16000,180000000600,10178839602,84177039230,15964268682,92281675000,256412630444,-28387219594,11933361054,10123892814,1679324406,104193633797,104193633797,4476193230]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r124,lp2e1ac4c320r97,lp2e1ac4c320r194,lp2e1ac4c320r222,lp2e1ac4c320r95,lp2e1ac4c320r223,lp2e1ac4c320r220,lp2e1ac4c320r224,lp2e1ac4c320r225],[6,45852495780,179999970000,63289934386,34902652792,16000,180000000600,10178839602,84177039230,15964268682,92281675000,256412630444,-28387219594,11933361054,10123892814,1679324406,104193633797,104193633797,4476193230]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r124,lp2e1ac4c320r194,lp2e1ac4c320r174,lp2e1ac4c320r222,lp2e1ac4c320r226,lp2e1ac4c320r197,lp2e1ac4c320r220,lp2e1ac4c320r227,lp2e1ac4c320r228],[6,45852495780,179999970000,63289934386,34902652792,16000,180000000600,10178839602,84177039230,15964268682,92281675000,-28387219594,160361904744,11933361054,10123892814,1679324406,104193633797,104193633797,4476193230]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r194,lp2e1ac4c320r174,lp2e1ac4c320r195,lp2e1ac4c320r196,lp2e1ac4c320r197,lp2e1ac4c320r220,lp2e1ac4c320r198,lp2e1ac4c320r109,lp2e1ac4c320r227],[6,45852495780,179999970000,63289934386,34902652792,16000,180000000600,10178839602,176458714230,15964268682,-28387219594,160361904744,11933361054,10123892814,1679324406,104193633797,4476193230,92281675000,104193633797]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r139,lp2e1ac4c320r211,lp2e1ac4c320r121,lp2e1ac4c320r90,lp2e1ac4c320r229,lp2e1ac4c320r194,lp2e1ac4c320r174,lp2e1ac4c320r195,lp2e1ac4c320r196,lp2e1ac4c320r197,lp2e1ac4c320r198,lp2e1ac4c320r109,lp2e1ac4c320r118,lp2e1ac4c320r230],[29,221620396270,168696077828,870000002900,46289175677,189055921290,14542745330,174513175960,759978146761,93576958381,-79033836051,775082539596,57677911761,48932148601,8116734629,21634933945,643810050988,65526435699,2908549066]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r211,lp2e1ac4c320r97,lp2e1ac4c320r231,lp2e1ac4c320r232,lp2e1ac4c320r233,lp2e1ac4c320r98,lp2e1ac4c320r225],[20,152841652600,39777870180,33746309380,533116657828,268668739624,118349902356,322150263208,72041656224,600000002000,33929465340,53214228940,231541390660,299009387896,66883242172,-416774535188,45806406203,5597748020,14920644100]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r211,lp2e1ac4c320r97,lp2e1ac4c320r231,lp2e1ac4c320r232,lp2e1ac4c320r234,lp2e1ac4c320r94,lp2e1ac4c320r218,lp2e1ac4c320r235,lp2e1ac4c320r228],[20,152841652600,533116657828,268668739624,118349902356,322150263208,72041656224,600000002000,33929465340,53214228940,231541390660,299009387896,66883242172,-416774535188,45806406203,39777870180,33746309380,5597748020,14920644100]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r97,lp2e1ac4c320r232,lp2e1ac4c320r200,lp2e1ac4c320r95,lp2e1ac4c320r201,lp2e1ac4c320r202,lp2e1ac4c320r113,lp2e1ac4c320r111,lp2e1ac4c320r208],[20,152841652600,39777870180,599999900000,66883242172,255267021036,138924898396,600000002000,33929465340,53214228940,299009387896,-416774535188,45806406203,33746309380,5597748020,14920644100,694624171980,-37127348964,-416774535188]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r97,lp2e1ac4c320r232,lp2e1ac4c320r200,lp2e1ac4c320r95,lp2e1ac4c320r201,lp2e1ac4c320r202,lp2e1ac4c320r118,lp2e1ac4c320r213],[20,152841652600,39777870180,599999900000,66883242172,37127348964,255267021036,138924898396,600000002000,33929465340,694624171980,299009387896,-416774535188,45806406203,33746309380,5597748020,14920644100,53214228940,416774535188]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r205,lp2e1ac4c320r211,lp2e1ac4c320r236,lp2e1ac4c320r232,lp2e1ac4c320r237,lp2e1ac4c320r174,lp2e1ac4c320r238,lp2e1ac4c320r94,lp2e1ac4c320r105,lp2e1ac4c320r230,lp2e1ac4c320r182],[12,91704991560,20247785628,107747200774,549211772097,397770878143,69805273584,360000001200,12375544863,112317719926,199966522658,539868064616,87566630200,600593848088,-118766058933,23866722108,3358648812,7982134341,8952386460]⟩]
private theorem lp2e1ac4c320k16:FQ.allOk 18 lp2e1ac4c320c16=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c17:List FQ.C:=[⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r169,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r232,lp2e1ac4c320r174,lp2e1ac4c320r238,lp2e1ac4c320r94,lp2e1ac4c320r105,lp2e1ac4c320r106,lp2e1ac4c320r239,lp2e1ac4c320r240,lp2e1ac4c320r241,lp2e1ac4c320r182,lp2e1ac4c320r242],[60,458524957800,101238928140,22549458811776,21421302809696,349026367920,1800000006000,1041936257970,10419364019700,22442347086840,-4238713640865,119333610540,16793244060,882293571150,3567745771880,2683872735940,416774551188,44761932300,731760706356]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r236,lp2e1ac4c320r232,lp2e1ac4c320r237,lp2e1ac4c320r174,lp2e1ac4c320r238,lp2e1ac4c320r94,lp2e1ac4c320r105,lp2e1ac4c320r106,lp2e1ac4c320r182,lp2e1ac4c320r243,lp2e1ac4c320r244],[32,244546644160,53994095008,771191906024,451984888660,186147396224,960000003200,555699337584,188807933976,114438913268,207428897848,328909582600,-118316557571,63644592288,8956396832,470556571280,23873030560,54287144544,321867555116]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r211,lp2e1ac4c320r232,lp2e1ac4c320r237,lp2e1ac4c320r174,lp2e1ac4c320r238,lp2e1ac4c320r94,lp2e1ac4c320r105,lp2e1ac4c320r106,lp2e1ac4c320r241,lp2e1ac4c320r182,lp2e1ac4c320r245],[18,137557487340,30371678442,539999910000,228384081412,104707910376,540000001800,89540449932,148693618306,3988975724,22409330110,489063665680,-27889979154,35800083162,5037973218,41647643886,15268259403,13428579690,584332214286]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r236,lp2e1ac4c320r232,lp2e1ac4c320r174,lp2e1ac4c320r238,lp2e1ac4c320r94,lp2e1ac4c320r105,lp2e1ac4c320r106,lp2e1ac4c320r246,lp2e1ac4c320r247,lp2e1ac4c320r182,lp2e1ac4c320r109],[12,91704991560,20247785628,1199282114905,4810459554,69805273584,360000001200,208387251594,239109775898,610730472120,585745650136,-115982021817,23866722108,3358648812,176458714230,223746122241,10178839602,8952386460,738466261053]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r169,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r229,lp2e1ac4c320r236,lp2e1ac4c320r232,lp2e1ac4c320r174,lp2e1ac4c320r238,lp2e1ac4c320r94,lp2e1ac4c320r105,lp2e1ac4c320r106,lp2e1ac4c320r248,lp2e1ac4c320r249,lp2e1ac4c320r182],[12,91704991560,20247785628,1372241028612,500523477904,69805273584,360000001200,208387251594,1182860897480,515355958172,1434658559388,1128617095576,-217770417837,23866722108,3358648812,176458714230,213197711148,20357679204,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r229,lp2e1ac4c320r236,lp2e1ac4c320r232,lp2e1ac4c320r174,lp2e1ac4c320r238,lp2e1ac4c320r94,lp2e1ac4c320r105,lp2e1ac4c320r106,lp2e1ac4c320r248,lp2e1ac4c320r249,lp2e1ac4c320r182],[12,91704991560,20247785628,500523477904,1372241028612,69805273584,360000001200,208387251594,1683384375384,515355958172,1434658559388,1128617095576,-217770417837,23866722108,3358648812,176458714230,213197711148,20357679204,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r205,lp2e1ac4c320r211,lp2e1ac4c320r236,lp2e1ac4c320r232,lp2e1ac4c320r237,lp2e1ac4c320r174,lp2e1ac4c320r217,lp2e1ac4c320r250,lp2e1ac4c320r230,lp2e1ac4c320r182],[12,91704991560,23866722108,20247785628,107747200774,549211772097,397770878143,69805273584,360000001200,12375544863,112317719926,199966522658,539868064616,87566630200,600593848088,118766058933,3358648812,7982134341,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r232,lp2e1ac4c320r237,lp2e1ac4c320r174,lp2e1ac4c320r217,lp2e1ac4c320r250,lp2e1ac4c320r106,lp2e1ac4c320r240,lp2e1ac4c320r241,lp2e1ac4c320r182],[12,91704991560,23866722108,20247785628,298554891392,1137941904268,442681784928,69805273584,360000001200,208387251594,132510920324,243920235452,585745650136,115982021817,3358648812,176458714230,30722524304,10178839602,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r229,lp2e1ac4c320r236,lp2e1ac4c320r232,lp2e1ac4c320r237,lp2e1ac4c320r251,lp2e1ac4c320r174,lp2e1ac4c320r217,lp2e1ac4c320r250,lp2e1ac4c320r106,lp2e1ac4c320r247,lp2e1ac4c320r182],[12,91704991560,23866722108,20247785628,975535992664,69805273584,360000001200,208387251594,442681784928,217521977618,550777536834,18009588471,8388669363,585745650136,115982021817,3358648812,176458714230,10178839602,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r229,lp2e1ac4c320r236,lp2e1ac4c320r232,lp2e1ac4c320r174,lp2e1ac4c320r217,lp2e1ac4c320r250,lp2e1ac4c320r106,lp2e1ac4c320r248,lp2e1ac4c320r249,lp2e1ac4c320r182],[12,91704991560,23866722108,20247785628,1372241028612,500523477904,69805273584,360000001200,208387251594,1182860897480,515355958172,1434658559388,1128617095576,217770417837,3358648812,176458714230,213197711148,20357679204,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r229,lp2e1ac4c320r236,lp2e1ac4c320r232,lp2e1ac4c320r174,lp2e1ac4c320r217,lp2e1ac4c320r250,lp2e1ac4c320r106,lp2e1ac4c320r248,lp2e1ac4c320r249,lp2e1ac4c320r182],[12,91704991560,23866722108,20247785628,500523477904,1372241028612,69805273584,360000001200,208387251594,1683384375384,515355958172,1434658559388,1128617095576,217770417837,3358648812,176458714230,213197711148,20357679204,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r205,lp2e1ac4c320r211,lp2e1ac4c320r236,lp2e1ac4c320r232,lp2e1ac4c320r237,lp2e1ac4c320r174,lp2e1ac4c320r181,lp2e1ac4c320r252,lp2e1ac4c320r230,lp2e1ac4c320r182],[12,91704991560,23866722108,20247785628,107747200774,549211772097,397770878143,69805273584,360000001200,12375544863,112317719926,199966522658,539868064616,87566630200,600593848088,3358648812,118766058933,7982134341,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r232,lp2e1ac4c320r237,lp2e1ac4c320r174,lp2e1ac4c320r181,lp2e1ac4c320r252,lp2e1ac4c320r106,lp2e1ac4c320r240,lp2e1ac4c320r241,lp2e1ac4c320r182],[12,91704991560,23866722108,20247785628,298554891392,1137941904268,442681784928,69805273584,360000001200,208387251594,132510920324,243920235452,585745650136,3358648812,115982021817,176458714230,30722524304,10178839602,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r229,lp2e1ac4c320r236,lp2e1ac4c320r232,lp2e1ac4c320r237,lp2e1ac4c320r251,lp2e1ac4c320r174,lp2e1ac4c320r181,lp2e1ac4c320r252,lp2e1ac4c320r106,lp2e1ac4c320r247,lp2e1ac4c320r182],[12,91704991560,23866722108,20247785628,975535992664,69805273584,360000001200,208387251594,442681784928,217521977618,550777536834,18009588471,8388669363,585745650136,3358648812,115982021817,176458714230,10178839602,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r35,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r229,lp2e1ac4c320r236,lp2e1ac4c320r232,lp2e1ac4c320r174,lp2e1ac4c320r181,lp2e1ac4c320r252,lp2e1ac4c320r106,lp2e1ac4c320r248,lp2e1ac4c320r249,lp2e1ac4c320r182],[12,91704991560,23866722108,20247785628,1372241028612,500523477904,69805273584,360000001200,208387251594,1182860897480,515355958172,1434658559388,1128617095576,3358648812,217770417837,176458714230,213197711148,20357679204,8952386460]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r101,lp2e1ac4c320r229,lp2e1ac4c320r236,lp2e1ac4c320r232,lp2e1ac4c320r174,lp2e1ac4c320r181,lp2e1ac4c320r252,lp2e1ac4c320r106,lp2e1ac4c320r248,lp2e1ac4c320r249,lp2e1ac4c320r182],[12,91704991560,23866722108,20247785628,500523477904,1372241028612,69805273584,360000001200,208387251594,1683384375384,515355958172,1434658559388,1128617095576,3358648812,217770417837,176458714230,213197711148,20357679204,8952386460]⟩]
private theorem lp2e1ac4c320k17:FQ.allOk 18 lp2e1ac4c320c17=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c18:List FQ.C:=[⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r88,lp2e1ac4c320r211,lp2e1ac4c320r236,lp2e1ac4c320r231,lp2e1ac4c320r232,lp2e1ac4c320r237,lp2e1ac4c320r207,lp2e1ac4c320r184,lp2e1ac4c320r235,lp2e1ac4c320r253],[42,83533527378,70867249698,1002022345010,138993238308,443029218702,1260000004200,71251877214,111749880774,575221237812,677977332990,158622064411,99355380579,-301466520336,3400714599,-435855435568,-320967470460,11755270842,31333352610]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r88,lp2e1ac4c320r211,lp2e1ac4c320r236,lp2e1ac4c320r231,lp2e1ac4c320r232,lp2e1ac4c320r237,lp2e1ac4c320r185,lp2e1ac4c320r186,lp2e1ac4c320r235,lp2e1ac4c320r253],[42,83533527378,70867249698,1002022345010,138993238308,443029218702,1260000004200,71251877214,111749880774,575221237812,677977332990,158622064411,99355380579,-301466520336,3400714599,-328866278748,106989156820,11755270842,31333352610]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r104,lp2e1ac4c320r169,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r88,lp2e1ac4c320r211,lp2e1ac4c320r236,lp2e1ac4c320r231,lp2e1ac4c320r232,lp2e1ac4c320r237,lp2e1ac4c320r187,lp2e1ac4c320r188,lp2e1ac4c320r235,lp2e1ac4c320r253],[42,83533527378,70867249698,1002022345010,138993238308,443029218702,1260000004200,71251877214,111749880774,575221237812,677977332990,158622064411,99355380579,-301466520336,3400714599,114887965108,320967470460,11755270842,31333352610]⟩]
private theorem lp2e1ac4c320k18:FQ.allOk 18 lp2e1ac4c320c18=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c19:List FQ.C:=[⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r211,lp2e1ac4c320r97,lp2e1ac4c320r194,lp2e1ac4c320r94,lp2e1ac4c320r218,lp2e1ac4c320r219,lp2e1ac4c320r254,lp2e1ac4c320r255,lp2e1ac4c320r202],[20,152841652600,599999900000,66883242172,268668739624,185233144528,255267021036,138924898396,600000002000,33929465340,53214228940,231541390660,299009387896,183225624812,39777870180,33746309380,5597748020,104193633797,104193633797,14920644100]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r211,lp2e1ac4c320r97,lp2e1ac4c320r194,lp2e1ac4c320r222,lp2e1ac4c320r95,lp2e1ac4c320r223,lp2e1ac4c320r254,lp2e1ac4c320r256,lp2e1ac4c320r225],[20,152841652600,599999900000,66883242172,268668739624,185233144528,255267021036,138924898396,600000002000,33929465340,53214228940,231541390660,299009387896,183225624812,39777870180,33746309380,5597748020,104193633797,104193633797,14920644100]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r211,lp2e1ac4c320r97,lp2e1ac4c320r194,lp2e1ac4c320r222,lp2e1ac4c320r226,lp2e1ac4c320r197,lp2e1ac4c320r254,lp2e1ac4c320r257,lp2e1ac4c320r228],[20,152841652600,599999900000,66883242172,268668739624,185233144528,255267021036,138924898396,600000002000,33929465340,53214228940,231541390660,299009387896,183225624812,39777870180,33746309380,5597748020,104193633797,104193633797,14920644100]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r83,lp2e1ac4c320r119,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r139,lp2e1ac4c320r211,lp2e1ac4c320r90,lp2e1ac4c320r97,lp2e1ac4c320r194,lp2e1ac4c320r258,lp2e1ac4c320r259,lp2e1ac4c320r197,lp2e1ac4c320r254,lp2e1ac4c320r198],[3,22926247890,59330530763,6286694598,18861352093,32156162308,14704843912,90000000300,5089419801,7982134341,2235295369,25253155643,28434158868,8048063100,15216062027,5966680527,5061946407,839662203,11028626934,2238096615]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r124,lp2e1ac4c320r178,lp2e1ac4c320r194,lp2e1ac4c320r260,lp2e1ac4c320r261,lp2e1ac4c320r183,lp2e1ac4c320r262,lp2e1ac4c320r263,lp2e1ac4c320r220,lp2e1ac4c320r227,lp2e1ac4c320r264],[6,179999970000,63289934386,34902652792,16000,180000000600,10178839602,84177039230,15964268682,92281675000,45852495780,-28387219594,11933361054,10123892814,29681045220,4476193230,1679324406,99155660579,68146020251,5037973218]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r101,lp2e1ac4c320r124,lp2e1ac4c320r90,lp2e1ac4c320r194,lp2e1ac4c320r265,lp2e1ac4c320r261,lp2e1ac4c320r183,lp2e1ac4c320r262,lp2e1ac4c320r263,lp2e1ac4c320r266,lp2e1ac4c320r267,lp2e1ac4c320r264,lp2e1ac4c320r184],[3,19377894903,3111396711,17451326396,8000,90000000300,5089419801,7982134341,17607267018,70622090097,-14193609797,28533570482,5061946407,14840522610,2238096615,839662203,5966680527,9538139637,2518986609,-22926247890]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r119,lp2e1ac4c320r129,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r120,lp2e1ac4c320r101,lp2e1ac4c320r194,lp2e1ac4c320r261,lp2e1ac4c320r262,lp2e1ac4c320r263,lp2e1ac4c320r266,lp2e1ac4c320r267,lp2e1ac4c320r264,lp2e1ac4c320r185,lp2e1ac4c320r186,lp2e1ac4c320r109,lp2e1ac4c320r268],[6,179999970000,63289934386,34902652792,16000,180000000600,10178839602,176458714230,15964268682,-28387219594,10123892814,4476193230,1679324406,11933361054,19076279274,104193633797,-14396879960,15284165260,92281675000,99155660579]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r70,lp2e1ac4c320r100,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r90,lp2e1ac4c320r194,lp2e1ac4c320r261,lp2e1ac4c320r269,lp2e1ac4c320r270,lp2e1ac4c320r271,lp2e1ac4c320r185,lp2e1ac4c320r186,lp2e1ac4c320r109,lp2e1ac4c320r266,lp2e1ac4c320r267,lp2e1ac4c320r106],[6,28387281594,48000,34902636792,180000000600,10178839602,34902636792,31644959193,145097333208,-28387203594,10123892814,4476193230,1679324406,8952386460,-14396879960,15284165260,155571673386,11933361054,15161866032,15680690511]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r194,lp2e1ac4c320r261,lp2e1ac4c320r262,lp2e1ac4c320r263,lp2e1ac4c320r266,lp2e1ac4c320r267,lp2e1ac4c320r264,lp2e1ac4c320r185,lp2e1ac4c320r186,lp2e1ac4c320r111,lp2e1ac4c320r113,lp2e1ac4c320r199],[3,89999985000,67510693386,17451326396,8000,90000000300,5089419801,7982134341,-14193609797,5061946407,2238096615,839662203,5966680527,9538139637,2518986609,-7198439980,7642082630,77785804693,104193625797,99155660579]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r119,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r139,lp2e1ac4c320r101,lp2e1ac4c320r124,lp2e1ac4c320r90,lp2e1ac4c320r178,lp2e1ac4c320r194,lp2e1ac4c320r265,lp2e1ac4c320r261,lp2e1ac4c320r262,lp2e1ac4c320r263,lp2e1ac4c320r266,lp2e1ac4c320r267,lp2e1ac4c320r264,lp2e1ac4c320r188],[3,19377894903,17451326396,8000,90000000300,5089419801,3111396711,7982134341,20718663729,67510693386,8085725280,-14193609797,28533570482,5061946407,2238096615,839662203,5966680527,9538139637,2518986609,14840522610]⟩]
private theorem lp2e1ac4c320k19:FQ.allOk 19 lp2e1ac4c320c19=true:=by decide +kernel
@[reducible] private noncomputable def lp2e1ac4c320c20:List FQ.C:=[⟨[lp2e1ac4c320r168,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r211,lp2e1ac4c320r178,lp2e1ac4c320r272,lp2e1ac4c320r218,lp2e1ac4c320r258,lp2e1ac4c320r259,lp2e1ac4c320r183,lp2e1ac4c320r269,lp2e1ac4c320r273,lp2e1ac4c320r254,lp2e1ac4c320r274],[20,599999900000,66883242172,268668739624,185233144528,163654208630,47312085990,600000002000,33929465340,53214228940,231541390660,152841652600,91612812406,15965078023,39777870180,17781231357,451851040496,14920644100,5597748020,87400389737,16793244060]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r211,lp2e1ac4c320r178,lp2e1ac4c320r194,lp2e1ac4c320r258,lp2e1ac4c320r259,lp2e1ac4c320r275,lp2e1ac4c320r183,lp2e1ac4c320r269,lp2e1ac4c320r273,lp2e1ac4c320r254,lp2e1ac4c320r276],[14,419999930000,34046207102,162523992900,110505107542,172300883516,90861397668,420000001400,23750625738,37249960258,162078973462,106989156820,115485874950,27844509126,19412609385,4209807181,341839853184,10444450870,3918423614,68146020251,15965078023]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r211,lp2e1ac4c320r178,lp2e1ac4c320r194,lp2e1ac4c320r258,lp2e1ac4c320r259,lp2e1ac4c320r183,lp2e1ac4c320r277,lp2e1ac4c320r263,lp2e1ac4c320r276,lp2e1ac4c320r278,lp2e1ac4c320r254],[6,179999970000,8964004510,58398685604,38918491146,71029622240,36126985448,180000000600,10178839602,15964268682,69462417198,45852495780,43866719302,11933361054,10123892814,138061953564,4476193230,1679324406,13876210177,4923823717,27095227086]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r119,lp2e1ac4c320r25,lp2e1ac4c320r35,lp2e1ac4c320r204,lp2e1ac4c320r30,lp2e1ac4c320r84,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r87,lp2e1ac4c320r211,lp2e1ac4c320r90,lp2e1ac4c320r178,lp2e1ac4c320r194,lp2e1ac4c320r258,lp2e1ac4c320r259,lp2e1ac4c320r183,lp2e1ac4c320r277,lp2e1ac4c320r263,lp2e1ac4c320r279,lp2e1ac4c320r254],[9,228371324469,13446006765,73721818229,72253946896,106544433360,54190478172,270000000900,15268259403,23946403023,90317415620,41628630531,68778743670,65800078953,17900041581,15185839221,207092930346,6714289845,2518986609,13428579690,40642840629]⟩,⟨[lp2e1ac4c320r168,lp2e1ac4c320r30,lp2e1ac4c320r93,lp2e1ac4c320r86,lp2e1ac4c320r139,lp2e1ac4c320r211,lp2e1ac4c320r121,lp2e1ac4c320r90,lp2e1ac4c320r229,lp2e1ac4c320r194,lp2e1ac4c320r259,lp2e1ac4c320r277,lp2e1ac4c320r263,lp2e1ac4c320r279,lp2e1ac4c320r185,lp2e1ac4c320r186,lp2e1ac4c320r109,lp2e1ac4c320r266,lp2e1ac4c320r271,lp2e1ac4c320r118,lp2e1ac4c320r230],[87,506088233484,2610000008700,138867527031,567167763870,43628235990,523539527880,2279934440283,280730875143,-237101508153,146796445803,64904801835,24350203887,129809603670,-208754759420,221620396270,1931430152964,173033735283,219847057464,196579307097,8725647198]⟩]
private theorem lp2e1ac4c320k20:FQ.allOk 20 lp2e1ac4c320c20=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x252:MixRules62 .aux 512 ⟨24182896868,30000003000,-25928612231,4731208599,30000008000,-30000000000,4731200599,0,7642082630,5000,1696473267,2660711447,-26726984124,30000000100,1988893509,1687315469,279887401⟩ 746032205:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2e1ac4c320k8 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ue ezr kwz z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2e1ac4c320k8 1 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ur ue ezr kwz z0x1 z0x2 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp2e1ac4c320k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp2e1ac4c320k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp2e1ac4c320k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit re ut z0x0 z0x1 d1x0 d2x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut ezr z0x0 z0x1 d1x0 d2x1 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut ez hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.limit re ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez hz.hw z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez hz.hw z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2e1ac4c320k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2e1ac4c320k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp2e1ac4c320k6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp2e1ac4c320k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor un ezr az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp2e1ac4c320k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz un ez ezr az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit re ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp2e1ac4c320k6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp2e1ac4c320k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor un av ez ezr hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp2e1ac4c320k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz av ez ezr az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k12 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit re ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp2e1ac4c320k4 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2e1ac4c320k8 2 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos ut z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 lp2e1ac4c320k8 3 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d3x0 d4x0 d4x3 d4x5 ve
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2e1ac4c320k8 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d3x1 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 lp2e1ac4c320k8 5 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d3x1 d4x0 d4x5 ve
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp2e1ac4c320k0 0 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp2e1ac4c320k4 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2e1ac4c320k8 6 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos kwz z0x1 d0x0 d0x1 d0x2 d1x0 d1x1 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp2e1ac4c320k4 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·rcases step53 T (10) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz uk z0x0 z0x1 d0x1 d0x2 d1x1 d2x1 d3x0 d3x2 d4x0 d5x0
        ·rcases h.neg hz with d6x0|⟨d6x0,d6x1⟩
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·exact False.elim (FQ.f2 lp2e1ac4c320k1 0 um d5x0 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2e1ac4c320k8 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um uk z0x1 d0x1 d0x2 d1x1 d4x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos um kwz z0x1 d0x0 d0x1 d0x2 d1x1 d2x1 d3x2 d4x0 d6x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2e1ac4c320k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.pay.pos um ut uv uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2e1ac4c320k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.pay.pos um ut uv uk ez kwz z0x1 d0x0 d0x1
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
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·rcases step53 p (20429) with d3x0|d3x0
      ·rcases step53 w (-5126) with d4x0|d4x0
       ·exact False.elim (FQ.f7 lp2e1ac4c320k5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.pay.floor ie d3x0 d4x0)
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.b0 h.cz h.pay.floor ut cm z0x1 d0x0 d1x0 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.b0 h.cz h.pay.floor ut cm hg z0x1 d0x0 d1x0 d2x1 d5x0
      ·rcases step53 w (-5126) with d4x0|d4x0
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases step53 p (20433) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.b0 h.cz h.pay.floor ut z0x1 d0x0 d2x1 d5x0 d6x0 d7x0
          ·exact False.elim (FQ.f8 lp2e1ac4c320k6 3 h.q.hv.1 h.q.hv.2 ut lf d0x0 d4x0 d6x0 d7x0)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK h.b0 h.cz ut lf z0x1 d0x0 d1x0 d2x1 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz ut hg lf z0x1 d0x0 d1x0 d2x1 d4x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.b0 h.cz h.pay.floor ut lf z0x1 d0x0 d1x0 d2x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.b0 h.cz h.pay.floor ut lf z0x1 d0x0 d1x0 d2x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.b0 h.cz h.pay.floor ut lf z0x1 d0x0 d1x0 d2x1 d5x0 d5x1
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.b0 h.cz ut cm z0x1 d0x0 d1x0 d2x1 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.b0 h.cz ut cm hg z0x1 d0x0 d1x0 d2x1 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uk cm hg lf z0x1 d0x0 d1x0 d2x1 d5x0 d5x1 d5x5
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut cm hg z0x0 z0x1 d0x0 d1x0 d2x1
   ·rcases hf with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.floor um av uk cm hg z0x1 d0x2 d1x0 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d1x0 d2x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 9 ζ h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp2e1ac4c320k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 10 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp2e1ac4c320k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp2e1ac4c320k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 13 ζ h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv cm hg z0x0 z0x2 d0x1 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 14 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ef gr her z0x0 z0x2 d0x1 d1x2 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 14 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k15 15 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 0 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d5x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 1 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um cm hg ef z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x1 d4x2
      ·rcases step53 r (513) with d4x0|d4x0
       ·exact False.elim (FQ.f5 lp2e1ac4c320k3 0 hg d0x0 d2x0 d3x1 d3x3 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 2 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 cm z0x0 z0x2 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d4x0
    ·exact False.elim (FQ.f3 lp2e1ac4c320k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp2e1ac4c320k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor um ut av cm gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor um ut av cm gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor um ut av cm gr her hw z0x0 z0x1 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp2e1ac4c320k19 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv hg hk hL hX wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp2e1ac4c320k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp2e1ac4c320k19 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp2e1ac4c320k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp2e1ac4c320k19 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp2e1ac4c320k1 3 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp2e1ac4c320k19 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re av ue hg hk lmu xmu wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d4x0
      ·have d5x0:=d4x0
       have d5x1:=d4x1
       rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k13 15 ζ h.q.hc h.q.hr h.q.hK h.b0 h.cz h.pay.pos re ut ue hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 10 ζ h.q.hc h.b0 h.cz h.pay.pos re av uk ue ie hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0 d6x1
     ·have vr:=hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k14 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d3x5 vr
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp2e1ac4c320k20 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp2e1ac4c320k20 1 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu2 xmu2 xmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp2e1ac4c320k20 2 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp2e1ac4c320k19 4 ζ h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp2e1ac4c320k20 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hk lmu xmu g0x0 y2 y d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lp2e1ac4c320k0 2 g0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp2e1ac4c320k19 5 ζ h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ue hk rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp2e1ac4c320k19 6 ζ h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d5x0
        ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp2e1ac4c320k19 7 ζ h.q.hr h.q.hK h.b0 h.cz h.pay.pos re ut ue hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp2e1ac4c320k20 4 ζ h.b0 h.cz h.pay.pos re av uk ue ie hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d6x0 d6x1
       ·have vr:=hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f19 lp2e1ac4c320k19 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d4x5 vr
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp2e1ac4c320k19 9 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos re ut uv ue cm hk rv xmu2 y2 y d1x0 d1x1 d2x0 d3x1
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
   ·exact False.elim (FQ.f8 lp2e1ac4c320k6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp2e1ac4c320k6 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (511) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lp2e1ac4c320k6 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (255) with d3x0|d3x0
       ·exact False.elim (FQ.f2 lp2e1ac4c320k1 4 h.q.he.2 d1x0 d3x0)
       ·exact False.elim (FQ.f7 lp2e1ac4c320k5 1 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 d3x0)
      ·exact False.elim (FQ.f8 lp2e1ac4c320k6 7 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d2x2)
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x1
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·exact False.elim (FQ.f9 lp2e1ac4c320k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 r (358) with d4x0|d4x0
        ·exact False.elim (FQ.f9 lp2e1ac4c320k7 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2e1ac4c320k14 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x2 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp2e1ac4c320k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k16 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases step53 p (1653) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 0 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0
      ·rcases step53 k (426) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.b0 h.cz ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz ut av high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d3x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0
      ·exact False.elim (FQ.f6 lp2e1ac4c320k4 1 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 4 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp2e1ac4c320k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp2e1ac4c320k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k17 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k18 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k18 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp2e1ac4c320k18 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x252

section ProofsLocalPay71PriceProofG25663x232
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp587251f200r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp587251f200r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp587251f200r2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lp587251f200r3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lp587251f200r4:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lp587251f200r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp587251f200r6:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def lp587251f200r7:FQ.R:=.le (.v 1) (.mul (2) (.k 256))
private noncomputable def lp587251f200r8:FQ.R:=.le (.v 1) (.mul (3) (.k 256))
private noncomputable def lp587251f200r9:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp587251f200r10:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp587251f200r11:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp587251f200r12:FQ.R:=.le (.mul (4) (.add (.k 88) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp587251f200r13:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp587251f200r14:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp587251f200r15:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp587251f200r16:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def lp587251f200r17:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def lp587251f200r18:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp587251f200r19:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp587251f200r20:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp587251f200r21:FQ.R:=.le (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.neg (.k 256))
private noncomputable def lp587251f200r22:FQ.R:=.le (.v 1) (.add (.v 2) (.v 4))
private noncomputable def lp587251f200r23:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 31))
private noncomputable def lp587251f200r24:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp587251f200r25:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp587251f200r26:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 256))
private noncomputable def lp587251f200r27:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 31))
private noncomputable def lp587251f200r28:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp587251f200r29:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp587251f200r30:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lp587251f200r31:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp587251f200r32:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 84))
private noncomputable def lp587251f200r33:FQ.R:=.le (.k 256) (.v 2)
private noncomputable def lp587251f200r34:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lp587251f200r35:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lp587251f200r36:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lp587251f200r37:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def lp587251f200r38:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lp587251f200r39:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp587251f200r40:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp587251f200r41:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lp587251f200r42:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp587251f200r43:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp587251f200r44:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp587251f200r45:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp587251f200r46:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp587251f200r47:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp587251f200r48:FQ.R:=.le (.neg (.v 1)) (.v 3)
private noncomputable def lp587251f200r49:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.k 34)) (.mul (31) (.v 1))) (.v 2)) (.v 5)) (.v 6)
private noncomputable def lp587251f200r50:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def lp587251f200r51:FQ.R:=.le (.v 6) (.k 10189)
private noncomputable def lp587251f200r52:FQ.R:=.le (.v 4) (.neg (.k 2566))
private noncomputable def lp587251f200r53:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp587251f200r54:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp587251f200r55:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp587251f200r56:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def lp587251f200r57:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp587251f200r58:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 256))
private noncomputable def lp587251f200r59:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp587251f200r60:FQ.R:=.le (.mul (2) (.v 2)) (.v 3)
private noncomputable def lp587251f200r61:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.k 34)) (.mul (31) (.v 1)))) (.mul (40) (.v 6))) (.k 66)) (.mul (3) (.add (.add (.v 7) (.mul (8) (.v 3))) (.mul (4) (.v 2))))
private noncomputable def lp587251f200r62:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp587251f200r63:FQ.R:=.le (.v 5) (.neg (.k 2566))
private noncomputable def lp587251f200r64:FQ.R:=.le (.v 7) (.k 10193)
private noncomputable def lp587251f200r65:FQ.R:=.le (.mul (256) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 4) (.v 6)) (.v 5)))
private noncomputable def lp587251f200r66:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp587251f200r67:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lp587251f200r68:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp587251f200r69:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp587251f200r70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lp587251f200r71:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lp587251f200r72:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp587251f200r73:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp587251f200r74:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp587251f200r75:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lp587251f200r76:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 256))
private noncomputable def lp587251f200r77:FQ.R:=.le (.v 7) (.k 212)
private noncomputable def lp587251f200r78:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (3222808854) (.v 3))) (.mul (21304984333) (.sub (.v 4) (.v 5)))) (.mul (-24527777187) (.v 6))) (.mul (3222800854) (.sub (.v 7) (.v 5)))) (.mul (5541035855) (.v 8))) (.mul (1226389359) (.v 9))) (.mul (1806571127) (.v 10))) (.mul (3233841718) (.v 11))) (.mul (1358129850) (.v 12))) (.mul (1105703733) (.v 13))) (.mul (214427438) (.v 14))) (.mul (538973603) (.v 15))) (.k 0)
private noncomputable def lp587251f200r79:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp587251f200r80:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp587251f200r81:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp587251f200r82:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp587251f200r83:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp587251f200r84:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp587251f200r85:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp587251f200r86:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp587251f200r87:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp587251f200r88:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp587251f200r89:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp587251f200r90:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp587251f200r91:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp587251f200r92:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp587251f200r93:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp587251f200r94:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp587251f200r95:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp587251f200r96:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp587251f200r97:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp587251f200r98:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lp587251f200r99:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp587251f200r100:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lp587251f200r101:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lp587251f200r102:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def lp587251f200r103:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lp587251f200r104:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp587251f200r105:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lp587251f200r106:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp587251f200r107:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lp587251f200r108:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def lp587251f200r109:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp587251f200r110:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp587251f200r111:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp587251f200r112:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp587251f200r113:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp587251f200r114:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lp587251f200r115:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp587251f200r116:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp587251f200r117:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def lp587251f200r118:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp587251f200r119:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp587251f200r120:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp587251f200r121:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp587251f200r122:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def lp587251f200r123:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp587251f200r124:FQ.R:=.le (.add (.sub (.v 16) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp587251f200r125:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def lp587251f200r126:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp587251f200r127:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp587251f200r128:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp587251f200r129:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp587251f200r130:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def lp587251f200r131:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def lp587251f200r132:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def lp587251f200r133:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp587251f200r134:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 130))
private noncomputable def lp587251f200r135:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp587251f200r136:FQ.R:=.le (.mul (4) (.add (.k 130) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp587251f200r137:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp587251f200r138:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp587251f200r139:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def lp587251f200r140:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp587251f200r141:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp587251f200r142:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp587251f200r143:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp587251f200r144:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp587251f200r145:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp587251f200r146:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp587251f200r147:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp587251f200r148:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp587251f200r149:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp587251f200r150:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp587251f200r151:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp587251f200r152:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp587251f200r153:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp587251f200r154:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp587251f200r155:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp587251f200r156:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lp587251f200r157:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def lp587251f200r158:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp587251f200r159:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def lp587251f200r160:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp587251f200r161:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp587251f200r162:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp587251f200r163:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (3222808854) (.v 3))) (.mul (21304984333) (.sub (.v 4) (.v 5)))) (.mul (-24527777187) (.v 6))) (.mul (3222800854) (.sub (.v 7) (.v 5)))) (.mul (5541035855) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (1226389359) (.v 9))) (.mul (1806571127) (.v 10))) (.mul (-18764075587) (.v 11))) (.mul (3233841718) (.v 12))) (.mul (1358129850) (.v 13))) (.mul (1105703733) (.v 14))) (.mul (214427438) (.v 15))) (.mul (538973603) (.v 16))) (.k 0)
private noncomputable def lp587251f200r164:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lp587251f200r165:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp587251f200r166:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp587251f200r167:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp587251f200r168:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp587251f200r169:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def lp587251f200r170:FQ.R:=.le (.v 7) (.neg (.k 2566))
private noncomputable def lp587251f200r171:FQ.R:=.le (.mul (256) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp587251f200r172:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp587251f200r173:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lp587251f200r174:FQ.R:=.le (.add (.k 10189) (.k 1)) (.v 9)
private noncomputable def lp587251f200r175:FQ.R:=.le (.add (.neg (.k 2566)) (.k 1)) (.v 7)
private noncomputable def lp587251f200r176:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.neg (.k 49)))
private noncomputable def lp587251f200r177:FQ.R:=.le (.mul (-12) (.k 256)) (.v 15)
private noncomputable def lp587251f200r178:FQ.R:=.le (.mul (-6) (.k 256)) (.v 16)
private noncomputable def lp587251f200r179:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lp587251f200r180:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp587251f200r181:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lp587251f200r182:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp587251f200r183:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lp587251f200r184:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lp587251f200r185:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp587251f200r186:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 15)
private noncomputable def lp587251f200r187:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp587251f200r188:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp587251f200r189:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp587251f200r190:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp587251f200r191:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp587251f200r192:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lp587251f200r193:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lp587251f200r194:FQ.R:=.le (.mul (3) (.k 256)) (.v 14)
private noncomputable def lp587251f200r195:FQ.R:=.le (.mul (9) (.k 256)) (.v 15)
private noncomputable def lp587251f200r196:FQ.R:=.le (.mul (15) (.k 256)) (.v 16)
private noncomputable def lp587251f200r197:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def lp587251f200r198:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def lp587251f200r199:FQ.R:=.le (.v 9) (.k 10193)
private noncomputable def lp587251f200r200:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lp587251f200r201:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp587251f200r202:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def lp587251f200r203:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def lp587251f200r204:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp587251f200r205:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def lp587251f200r206:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp587251f200r207:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lp587251f200r208:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp587251f200r209:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp587251f200r210:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp587251f200r211:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp587251f200r212:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def lp587251f200r213:FQ.R:=.le (.mul (-5) (.k 256)) (.v 15)
private noncomputable def lp587251f200r214:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp587251f200r215:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def lp587251f200r216:FQ.R:=.le (.mul (-2) (.k 256)) (.v 16)
private noncomputable def lp587251f200r217:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lp587251f200r218:FQ.R:=.le (.mul (2) (.k 256)) (.v 15)
private noncomputable def lp587251f200r219:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def lp587251f200r220:FQ.R:=.le (.mul (0) (.k 256)) (.v 16)
private noncomputable def lp587251f200r221:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def lp587251f200r222:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lp587251f200r223:FQ.R:=.le (.mul (3) (.k 256)) (.v 16)
private noncomputable def lp587251f200r224:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def lp587251f200r225:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp587251f200r226:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def lp587251f200r227:FQ.R:=.le (.mul (-9) (.k 256)) (.v 15)
private noncomputable def lp587251f200r228:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lp587251f200r229:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lp587251f200r230:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def lp587251f200r231:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lp587251f200r232:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def lp587251f200r233:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 89))
private noncomputable def lp587251f200r234:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp587251f200r235:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lp587251f200r236:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp587251f200r237:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 87))
private noncomputable def lp587251f200r238:FQ.R:=.le (.v 7) (.k 341)
private noncomputable def lp587251f200r239:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def lp587251f200r240:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 7)
private noncomputable def lp587251f200r241:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp587251f200r242:FQ.R:=.le (.v 17) (.k 0)
private noncomputable def lp587251f200r243:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lp587251f200r244:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 17)
private noncomputable def lp587251f200r245:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp587251f200r246:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp587251f200r247:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 88))
private noncomputable def lp587251f200r248:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp587251f200r249:FQ.R:=.le (.mul (4) (.add (.k 88) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp587251f200r250:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def lp587251f200r251:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def lp587251f200r252:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp587251f200r253:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def lp587251f200r254:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def lp587251f200r255:FQ.R:=.le (.v 9) (.k 798)
private noncomputable def lp587251f200r256:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def lp587251f200r257:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lp587251f200r258:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp587251f200r259:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp587251f200r260:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp587251f200r261:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp587251f200r262:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def lp587251f200r263:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp587251f200r264:FQ.R:=.le (.mul (-8) (.k 256)) (.v 15)
private noncomputable def lp587251f200r265:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp587251f200r266:FQ.R:=.le (.mul (-4) (.k 256)) (.v 16)
private noncomputable def lp587251f200r267:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp587251f200r268:FQ.R:=.le (.v 18) (.k 256)
private noncomputable def lp587251f200r269:FQ.R:=.le (.v 18) (.mul (2) (.k 256))
private noncomputable def lp587251f200r270:FQ.R:=.le (.v 18) (.mul (3) (.k 256))
private noncomputable def lp587251f200r271:FQ.R:=.le (.sub (.v 18) (.k 256)) (.v 13)
private noncomputable def lp587251f200r272:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lp587251f200r273:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def lp587251f200r274:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lp587251f200r275:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def lp587251f200r276:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def lp587251f200r277:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp587251f200r278:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp587251f200r279:FQ.R:=.le (.mul (4) (.v 11)) (.v 17)
private noncomputable def lp587251f200r280:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def lp587251f200r281:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def lp587251f200r282:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def lp587251f200r283:FQ.R:=.le (.sub (.v 19) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lp587251f200r284:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def lp587251f200r285:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def lp587251f200r286:FQ.R:=.le (.v 19) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lp587251f200r287:FQ.R:=.le (.mul (4) (.v 11)) (.v 19)
@[reducible] private noncomputable def lp587251f200c0:List FQ.C:=[⟨[lp587251f200r0,lp587251f200r1],[1,1]⟩,⟨[lp587251f200r1,lp587251f200r0],[1,1]⟩,⟨[lp587251f200r2,lp587251f200r3],[1,1]⟩]
private theorem lp587251f200k0:FQ.allOk 1 lp587251f200c0=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c1:List FQ.C:=[⟨[lp587251f200r4,lp587251f200r5,lp587251f200r6],[4,1,1]⟩,⟨[lp587251f200r4,lp587251f200r5,lp587251f200r7],[4,1,1]⟩,⟨[lp587251f200r4,lp587251f200r5,lp587251f200r8],[4,1,1]⟩,⟨[lp587251f200r9,lp587251f200r10,lp587251f200r11],[2,1,1]⟩,⟨[lp587251f200r9,lp587251f200r12,lp587251f200r11],[2,1,1]⟩]
private theorem lp587251f200k1:FQ.allOk 2 lp587251f200c1=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c2:List FQ.C:=[⟨[lp587251f200r13,lp587251f200r14],[1,1]⟩,⟨[lp587251f200r15,lp587251f200r16],[1,1]⟩,⟨[lp587251f200r17,lp587251f200r18],[1,1]⟩,⟨[lp587251f200r18,lp587251f200r17],[1,1]⟩]
private theorem lp587251f200k2:FQ.allOk 3 lp587251f200c2=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c3:List FQ.C:=[⟨[lp587251f200r19,lp587251f200r20,lp587251f200r21,lp587251f200r22,lp587251f200r23],[4,4,1,4,4]⟩]
private theorem lp587251f200k3:FQ.allOk 5 lp587251f200c3=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c4:List FQ.C:=[⟨[lp587251f200r9,lp587251f200r24,lp587251f200r25,lp587251f200r26,lp587251f200r27],[4,4,4,1,4]⟩,⟨[lp587251f200r19,lp587251f200r20,lp587251f200r28,lp587251f200r29,lp587251f200r30,lp587251f200r31,lp587251f200r32],[5,3,3,3,4,1,6]⟩,⟨[lp587251f200r9,lp587251f200r20,lp587251f200r33,lp587251f200r34,lp587251f200r35,lp587251f200r36,lp587251f200r37],[3,3,4,3,1,2,8]⟩,⟨[lp587251f200r19,lp587251f200r20,lp587251f200r28,lp587251f200r38,lp587251f200r39,lp587251f200r40,lp587251f200r41],[5,3,3,4,1,3,6]⟩,⟨[lp587251f200r19,lp587251f200r20,lp587251f200r42,lp587251f200r43,lp587251f200r44,lp587251f200r45],[2,1,1,1,-3,1]⟩]
private theorem lp587251f200k4:FQ.allOk 6 lp587251f200c4=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c5:List FQ.C:=[⟨[lp587251f200r9,lp587251f200r46,lp587251f200r47,lp587251f200r48,lp587251f200r49,lp587251f200r50,lp587251f200r51,lp587251f200r52],[39,38,1,8,1,1,1,4]⟩]
private theorem lp587251f200k5:FQ.allOk 7 lp587251f200c5=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c6:List FQ.C:=[⟨[lp587251f200r9,lp587251f200r20,lp587251f200r28,lp587251f200r29,lp587251f200r53,lp587251f200r54,lp587251f200r55,lp587251f200r56,lp587251f200r57],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp587251f200r9,lp587251f200r20,lp587251f200r28,lp587251f200r29,lp587251f200r53,lp587251f200r54,lp587251f200r55,lp587251f200r58,lp587251f200r57],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp587251f200r9,lp587251f200r20,lp587251f200r28,lp587251f200r29,lp587251f200r53,lp587251f200r54,lp587251f200r55,lp587251f200r59,lp587251f200r57],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp587251f200r9,lp587251f200r46,lp587251f200r60,lp587251f200r61,lp587251f200r62,lp587251f200r63,lp587251f200r64,lp587251f200r65],[155,155,6,1,30,60,3,10]⟩,⟨[lp587251f200r9,lp587251f200r46,lp587251f200r47,lp587251f200r29,lp587251f200r66,lp587251f200r67,lp587251f200r68,lp587251f200r69,lp587251f200r70],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp587251f200r9,lp587251f200r46,lp587251f200r47,lp587251f200r29,lp587251f200r66,lp587251f200r67,lp587251f200r68,lp587251f200r69,lp587251f200r71],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp587251f200r9,lp587251f200r46,lp587251f200r72,lp587251f200r73,lp587251f200r74,lp587251f200r75,lp587251f200r76,lp587251f200r77],[12,8,4,4,12,8,-3,12]⟩]
private theorem lp587251f200k6:FQ.allOk 8 lp587251f200c6=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c7:List FQ.C:=[⟨[lp587251f200r78,lp587251f200r79,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r83,lp587251f200r84,lp587251f200r85,lp587251f200r86,lp587251f200r87,lp587251f200r88,lp587251f200r89,lp587251f200r90,lp587251f200r91,lp587251f200r92,lp587251f200r93,lp587251f200r94],[3,16623107565,7000,32000,89999992000,8000,9701525154,3679168077,28583355561,16416596439,44999976000,-9668410562,4074389550,3317111199,643282314,1616920809,5419713381]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r83,lp587251f200r84,lp587251f200r85,lp587251f200r95,lp587251f200r96,lp587251f200r89,lp587251f200r90,lp587251f200r91,lp587251f200r92,lp587251f200r93,lp587251f200r97,lp587251f200r98],[2,11082071710,300000000000,70944439626,109055570374,60000000000,6467683436,2452778718,24527785187,49055554374,-66445601708,2716259700,2211407466,428854876,1077947206,20914642933,179999984000]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r47,lp587251f200r81,lp587251f200r82,lp587251f200r83,lp587251f200r84,lp587251f200r85,lp587251f200r99,lp587251f200r87,lp587251f200r88,lp587251f200r89,lp587251f200r90,lp587251f200r91,lp587251f200r92,lp587251f200r93,lp587251f200r100],[1,5541035855,19055563374,9500,29999998500,1500,3233841718,1226389359,1806571127,24527769187,24527777187,-3222802354,1358129850,1105703733,214427438,538973603,3500]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r83,lp587251f200r85,lp587251f200r99,lp587251f200r87,lp587251f200r88,lp587251f200r89,lp587251f200r90,lp587251f200r91,lp587251f200r92,lp587251f200r101,lp587251f200r102],[3,16623107565,57166711122,7000,32000,89999992000,8000,3679168077,5419713381,73583307561,73583331561,-9668410562,4074389550,3317111199,643282314,9701525154,1616920809]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r80,lp587251f200r82,lp587251f200r84,lp587251f200r85,lp587251f200r95,lp587251f200r96,lp587251f200r104,lp587251f200r105,lp587251f200r106,lp587251f200r107,lp587251f200r108,lp587251f200r97,lp587251f200r109,lp587251f200r110],[2,11082071710,2716259700,26000,60000000000,6467683436,2452778718,24527785187,19999968000,20000000000,2102030945,428854876,2211407466,1077947206,20914642933,19999984000,29055586374]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r9,lp587251f200r82,lp587251f200r84,lp587251f200r85,lp587251f200r95,lp587251f200r96,lp587251f200r105,lp587251f200r106,lp587251f200r107,lp587251f200r108,lp587251f200r97,lp587251f200r111,lp587251f200r112,lp587251f200r110],[2,11082071710,2716259700,29999987000,60000000000,6467683436,2452778718,24527785187,29999981000,4602034195,428854876,2211407466,1077947206,20914642933,16000,30000013000,19055573374]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r113,lp587251f200r82,lp587251f200r83,lp587251f200r84,lp587251f200r85,lp587251f200r96,lp587251f200r106,lp587251f200r114,lp587251f200r107,lp587251f200r108,lp587251f200r94,lp587251f200r115,lp587251f200r116,lp587251f200r110],[6,33246215130,8148779100,78000,179999984000,16000,19403050308,7358336154,14000,1286564628,-8693899165,6634222398,3233841618,10839426762,179999904000,147166711122,147166727122]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r80,lp587251f200r82,lp587251f200r85,lp587251f200r118,lp587251f200r95,lp587251f200r119,lp587251f200r120,lp587251f200r96,lp587251f200r121,lp587251f200r105,lp587251f200r106,lp587251f200r101,lp587251f200r102],[4,22164143420,5432519400,4422814932,52000,120000000000,4905557436,61769712480,7226284508,21888827252,32000,98111108748,98111140748,18731855077,857709752,12935366872,2155894412]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r80,lp587251f200r82,lp587251f200r84,lp587251f200r85,lp587251f200r118,lp587251f200r95,lp587251f200r119,lp587251f200r120,lp587251f200r96,lp587251f200r121,lp587251f200r106,lp587251f200r122,lp587251f200r123],[4,22164143420,5432519400,4422814932,52000,120000000000,12935366872,4905557436,61769712480,7226284508,21888827252,32000,98111108748,98111140748,857709752,18731855077,2155894412]⟩]
private theorem lp587251f200k7:FQ.allOk 16 lp587251f200c7=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c8:List FQ.C:=[⟨[lp587251f200r78,lp587251f200r79,lp587251f200r9,lp587251f200r82,lp587251f200r83,lp587251f200r84,lp587251f200r85,lp587251f200r95,lp587251f200r96,lp587251f200r88,lp587251f200r89,lp587251f200r90,lp587251f200r91,lp587251f200r92,lp587251f200r93,lp587251f200r97,lp587251f200r124,lp587251f200r125],[6,33246215130,114333394244,179999984000,16000,19403050308,7358336154,40750100683,114333408244,32833254878,209330123364,8148779100,6634222398,1286564628,3233841618,29910673921,228666944488,114333472244]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r82,lp587251f200r83,lp587251f200r84,lp587251f200r85,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r89,lp587251f200r90,lp587251f200r91,lp587251f200r92,lp587251f200r93,lp587251f200r97,lp587251f200r124,lp587251f200r125,lp587251f200r127],[98,543021513790,2867889356716,72110643284,316916488364,58297341930,1201861474163,1846443119528,402557006668,4780053202096,133096725300,108358965834,21013888924,52819413094,1024817503717,6189443488260,1856945439090,30944407626]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r47,lp587251f200r82,lp587251f200r83,lp587251f200r84,lp587251f200r85,lp587251f200r95,lp587251f200r96,lp587251f200r89,lp587251f200r90,lp587251f200r91,lp587251f200r92,lp587251f200r93,lp587251f200r97,lp587251f200r124,lp587251f200r125,lp587251f200r128],[402,2227496413710,2951004642444,10588332436780,1471667563220,1300004370636,198675224074,4930084822587,9124333183564,22839773892700,545968199700,444492900666,86199830076,216667388406,4203843229533,27078673890448,8388504225954,147166649122]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r84,lp587251f200r129,lp587251f200r88,lp587251f200r126,lp587251f200r130,lp587251f200r131,lp587251f200r132,lp587251f200r133,lp587251f200r108,lp587251f200r134],[2,11082071710,2716259700,2211407466,110375074310,275898668762,29433354616,60000000000,6467683436,12131837958,264107278,146902627816,132055632,-26139191607,428854876,2452778718,1077947206,6197972618]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r135,lp587251f200r129,lp587251f200r88,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r108,lp587251f200r136],[2,11082071710,2716259700,2211407466,66059816,141259950536,105469494874,22008980646,60000000000,6467683436,2452778718,2452778718,17235474856,29433360616,-6516961863,428854876,1077947206,3613142254]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r135,lp587251f200r129,lp587251f200r88,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r133,lp587251f200r101,lp587251f200r102],[4,22164143420,5432519400,4422814932,81427820347,381881313057,154935284811,27758821149,120000000000,3098986309,12131841944,21824951823,145582135328,-27486492742,857709752,1806571127,12935366872,2155894412]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r84,lp587251f200r129,lp587251f200r88,lp587251f200r126,lp587251f200r130,lp587251f200r131,lp587251f200r132,lp587251f200r137,lp587251f200r133,lp587251f200r108],[12,66492430260,16297558200,13268444796,259382225690,1255622778711,539181525849,360000000000,38806100616,54197109894,38772479376,472349574108,19386251646,-94855423462,2573129256,3098986309,5419713381,6467683236]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r129,lp587251f200r88,lp587251f200r126,lp587251f200r130,lp587251f200r131,lp587251f200r132,lp587251f200r137,lp587251f200r133,lp587251f200r101,lp587251f200r102],[12,66492430260,16297558200,13268444796,259382225690,1255622778711,539181525849,360000000000,54197109894,38772479376,472349574108,19386251646,-94855423462,2573129256,3098986309,5419713381,38806100616,6467683236]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r131,lp587251f200r132,lp587251f200r137,lp587251f200r97,lp587251f200r139,lp587251f200r108],[2,11082071710,2716259700,2211407466,52827837028,67860241184,24527783194,60000000000,6467683436,36791696770,24527785187,44967589844,-22051231077,428854876,817592906,20914642933,49055590360,1077947206]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r131,lp587251f200r132,lp587251f200r137,lp587251f200r97,lp587251f200r139,lp587251f200r101,lp587251f200r102],[2,11082071710,2716259700,2211407466,52827837028,67860241184,24527783194,60000000000,36791696770,24527785187,44967589844,-22051231077,428854876,817592906,20914642933,49055590360,6467683436,1077947206]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r140,lp587251f200r108,lp587251f200r141],[2,11082071710,2716259700,2211407466,30659769961,138675124158,76036150258,24527783194,60000000000,6467683436,24527785187,73583377540,-13875298017,428854876,20914642933,1226389359,1077947206,12263893590]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r135,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r108,lp587251f200r142],[36,199477290780,48892674600,39805334388,3134651885856,2716902239744,1080000000000,116418301848,220750060704,3986,441500133366,1589400813180,1324500723972,-249755352348,7719387768,376463572794,19403049708,22075006469]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r86,lp587251f200r95,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r108,lp587251f200r143,lp587251f200r144],[4,22164143420,5432519400,4422814932,32072296516,152072284516,49055622360,120000000000,12935366872,49055590360,24527747208,49055570374,-27750596034,857709752,41829285866,2155894412,1226390159,1226388559]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r125,lp587251f200r108,lp587251f200r145],[2,11082071710,2716259700,2211407466,49055610346,101883443388,88300043848,6131942809,60000000000,6467683436,24527785187,36791696770,-13875298017,428854876,20914642933,18395840385,1077947206,1226389359]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r108,lp587251f200r146],[4,22164143420,5432519400,4422814932,32703788212,154711312416,176600087696,49055566388,120000000000,12935366872,16351858120,49055570374,49055606360,-27750596034,857709752,41829285866,2155894412,408796453]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r108,lp587251f200r147],[8,44328286840,10865038800,8845629864,98111292664,374830057312,353200175392,98111132776,240000000000,25870733744,16351858120,98111140748,130814928960,-55501192068,1715419504,83658571732,4311788824,408796453]⟩]
private theorem lp587251f200k8:FQ.allOk 17 lp587251f200c8=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c9:List FQ.C:=[⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r138,lp587251f200r95,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r137,lp587251f200r97,lp587251f200r140,lp587251f200r101,lp587251f200r102],[60,332462151300,81487791000,66342223980,919792969285,4528170532440,2649001435020,1800000000000,367916688120,735833555610,2207501206620,-416258920580,12865646280,3986,627439287990,36791674791,194030503080,32338416180]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r88,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r148,lp587251f200r108,lp587251f200r149,lp587251f200r141],[8,44328286840,10865038800,8845629864,94245851405,338669692322,240000000000,25870733744,44336190134,156977845952,53774950614,-55501192068,1715419504,29883621118,3679168877,4311788824,1226388559,122638951900]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r148,lp587251f200r108,lp587251f200r142],[40,221641434200,54325194000,44228149320,3482946410295,3018780036080,1200000000000,129353668720,245277911660,490555703740,1766000837100,1471667391360,-277505960340,8577097520,418292858660,1993,21558944120,24527785187]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r108,lp587251f200r144],[2,11082071710,2716259700,2211407466,100563973424,77355656208,24527783194,60000000000,6467683436,12263893590,24527785187,88300043848,24527803180,-13875298017,428854876,20914642933,1077947206,1226389359]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r148,lp587251f200r108,lp587251f200r145],[4,22164143420,5432519400,4422814932,170468212873,130183525236,73583353568,120000000000,12935366872,49055570374,152072300516,49055606360,-27750596034,857709752,41829285866,1226389359,2155894412,1226389359]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r108,lp587251f200r146],[4,22164143420,5432519400,4422814932,209303875908,154711312416,49055566388,120000000000,12935366872,16351858120,49055570374,176600087696,49055606360,-27750596034,857709752,41829285866,2155894412,408796453]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r108,lp587251f200r147],[8,44328286840,10865038800,8845629864,451311468056,374830057312,98111132776,240000000000,25870733744,16351858120,98111140748,353200175392,130814928960,-55501192068,1715419504,83658571732,4311788824,408796453]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r88,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r148,lp587251f200r108,lp587251f200r150,lp587251f200r141],[4,22164143420,5432519400,4422814932,56320839895,163202903366,120000000000,12935366872,40563923452,46695854261,8491646922,-27750596034,857709752,33337638944,1226390159,2155894412,1226388559,49055590360]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r108,lp587251f200r144],[2,11082071710,2716259700,2211407466,12263929576,77355656208,88300043848,24527783194,60000000000,6467683436,12263893590,24527785187,24527803180,-13875298017,428854876,20914642933,1077947206,1226389359]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r148,lp587251f200r108,lp587251f200r145],[4,22164143420,5432519400,4422814932,18395912357,130183525236,152072300516,73583353568,120000000000,12935366872,49055570374,49055606360,-27750596034,857709752,41829285866,1226389359,2155894412,1226389359]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r148,lp587251f200r108,lp587251f200r151],[4,22164143420,5432519400,4422814932,18395912357,130183525236,152072300516,73583353568,120000000000,12935366872,49055570374,49055606360,-27750596034,857709752,41829285866,1226389359,2155894412,1226389359]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r88,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r148,lp587251f200r108,lp587251f200r152,lp587251f200r141],[24,132984860520,32595116400,26536889592,374716696140,942425763426,720000000000,77612201232,255647426302,267911239976,38685995942,-166503576204,5146258512,212289719254,7358340954,12935366472,1226388559,269805770980]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r88,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r148,lp587251f200r108,lp587251f200r153,lp587251f200r141],[56,310298007880,76055271600,61919409048,776227872940,2235785104764,1680000000000,181095136208,567894928328,666005845244,118883056908,-388508344476,12007936528,466726945216,19622239344,30182521768,1226388559,637722722680]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r108,lp587251f200r153,lp587251f200r142],[240,1329848605200,325951164000,265368895920,20897678999880,18112681013680,7200000000000,776122012320,1471667071360,2943334222440,10596005261760,8830004507600,-1665035762040,51462585120,2509757151960,129353664720,1993,147166699164]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r131,lp587251f200r132,lp587251f200r137,lp587251f200r97,lp587251f200r148,lp587251f200r101,lp587251f200r102],[18,99738645390,24446337300,19902667194,181116991092,328672526086,367916819826,540000000000,183958499850,220750066683,392444411006,-112613796563,3859693884,2452777118,188231786397,7358338554,58209150924,9701524854]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r125,lp587251f200r154,lp587251f200r108],[2,11082071710,2716259700,2211407466,101883443388,82168133039,6131942809,60000000000,6467683436,24527785187,6131910809,36791696770,-13875298017,428854876,20914642933,18395840385,1226389359,1077947206]⟩]
private theorem lp587251f200k9:FQ.allOk 17 lp587251f200c9=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c10:List FQ.C:=[⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r125,lp587251f200r154,lp587251f200r101,lp587251f200r102],[2,11082071710,2716259700,2211407466,101883443388,82168133039,6131942809,60000000000,24527785187,6131910809,36791696770,-13875298017,428854876,20914642933,18395840385,1226389359,6467683436,1077947206]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r99,lp587251f200r95,lp587251f200r96,lp587251f200r88,lp587251f200r131,lp587251f200r132,lp587251f200r127,lp587251f200r108,lp587251f200r149,lp587251f200r141],[12,66492430260,16297558200,13268444796,205754232455,599983760408,360000000000,38806100616,10362101478,11316752046,161883391388,135849959076,-83251788102,2573129256,3679168877,6467683236,3679167277,331125182930]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r127,lp587251f200r108,lp587251f200r142],[20,110820717100,27162597000,22114074660,1741473000865,1509389719090,600000000000,64676834360,122639075410,245277851870,883000418550,735833536240,-138752980170,4288548760,209146429330,1993,10779472060,12263891597]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r108,lp587251f200r143,lp587251f200r144],[4,22164143420,5432519400,4422814932,127544537308,32072296516,73583369568,120000000000,12935366872,49055590360,49055570374,152072284516,-27750596034,857709752,41829285866,2155894412,1226390159,1226388559]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r127,lp587251f200r108,lp587251f200r145],[22,121902788810,29878856700,24325482126,1271766271129,1010342834958,269805615134,660000000000,71144517796,269805637057,934508801558,367916983700,-152628278187,4717403636,230061072263,3679168077,11857419266,9811114872]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r88,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r108,lp587251f200r155,lp587251f200r150,lp587251f200r141],[4,22164143420,5432519400,4422814932,86980593870,163202903366,120000000000,12935366872,40563923452,16036100286,8491646922,-27750596034,857709752,33337638944,2155894412,1226390159,1226388559,49055590360]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r108,lp587251f200r155,lp587251f200r142],[40,221641434200,54325194000,44228149320,3482946460120,3018780036080,1200000000000,129353668720,245277911660,490555703740,1766000837100,1471667391360,-277505960340,8577097520,418292858660,21558944120,1993,24527785187]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r108,lp587251f200r143,lp587251f200r144],[4,22164143420,5432519400,4422814932,32072296516,127544537308,73583369568,120000000000,12935366872,49055590360,49055570374,24527747208,-27750596034,857709752,41829285866,2155894412,1226390159,1226388559]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r127,lp587251f200r108,lp587251f200r145],[22,121902788810,29878856700,24325482126,337257469571,1010342834958,934508801558,269805615134,660000000000,71144517796,269805637057,367916983700,-152628278187,4717403636,230061072263,3679168077,11857419266,9811114872]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r127,lp587251f200r108,lp587251f200r151],[22,121902788810,29878856700,24325482126,337257469571,1010342834958,934508801558,269805615134,660000000000,71144517796,269805637057,367916983700,-152628278187,4717403636,230061072263,3679168077,11857419266,9811114872]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r88,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r127,lp587251f200r108,lp587251f200r152,lp587251f200r141],[48,265969721040,65190232800,53073779184,970183620900,1995226641162,1440000000000,155224402464,523558754194,339600054512,65108090294,-333007152408,10292517024,436843340098,7358340954,25870732944,3679167277,735833967400]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r108,lp587251f200r152,lp587251f200r142],[120,664924302600,162975582000,132684447960,10448839420220,9056340347400,3600000000000,388061006160,735833575540,1471667111220,5298002630880,4415002174080,-832517881020,25731292560,1254878575980,64676832360,1993,73583349582]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r88,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r127,lp587251f200r108,lp587251f200r153,lp587251f200r141],[104,576267728920,141245504400,114993188232,1918106148100,4488553583316,3120000000000,336319538672,1054662009752,760327899956,220782819972,-721515496884,22300453552,866778612544,19622239344,56053254712,3679167277,1716945838600]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r131,lp587251f200r132,lp587251f200r137,lp587251f200r97,lp587251f200r127,lp587251f200r101,lp587251f200r102],[30,166231075650,40743895500,33171111990,571667398800,809417358730,367916747910,900000000000,478292066010,367916777805,662249950070,-171337797485,6432823140,7358334554,313719643995,7358338554,97015251540,16169208090]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r88,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r128,lp587251f200r108,lp587251f200r149,lp587251f200r141],[10,55410358550,13581298500,11057037330,150000041930,542910103905,300000000000,32338417180,27826471090,159430618670,94812454845,-69376490085,2144274380,9760759820,3679168877,5389736030,2452777918,282069600570]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r128,lp587251f200r108,lp587251f200r142],[20,110820717100,27162597000,22114074660,1741473060655,1509389818740,600000000000,64676834360,122639055480,245277851870,883000438480,735833576100,-138752980170,4288548760,209146429330,1993,10779472060,12263891597]⟩]
private theorem lp587251f200k10:FQ.allOk 17 lp587251f200c10=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c11:List FQ.C:=[⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r128,lp587251f200r108,lp587251f200r145],[20,110820717100,27162597000,22114074660,1207993978475,1018834433880,245277831940,600000000000,64676834360,245277851870,883000438480,367916967700,-138752980170,4288548760,209146429330,3679168077,10779472060,8584725513]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r88,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r128,lp587251f200r108,lp587251f200r150,lp587251f200r141],[6,33246215130,8148779100,6634222398,99811136830,281596059819,180000000000,19403050308,60845885178,54713904404,12737470383,-41625894051,1286564628,50006458416,1226390159,3233841618,2452777918,110375090310]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r128,lp587251f200r108,lp587251f200r145],[20,110820717100,27162597000,22114074660,324993539995,1018834433880,883000438480,245277831940,600000000000,64676834360,245277851870,367916967700,-138752980170,4288548760,209146429330,3679168077,10779472060,8584725513]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r126,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r128,lp587251f200r108,lp587251f200r151],[20,110820717100,27162597000,22114074660,324993539995,1018834433880,883000438480,245277831940,600000000000,64676834360,245277851870,367916967700,-138752980170,4288548760,209146429330,3679168077,10779472060,8584725513]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r88,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r128,lp587251f200r108,lp587251f200r152,lp587251f200r141],[18,99738645390,24446337300,19902667194,336225079260,807996510687,540000000000,58209150924,194801545124,151877823622,25948521559,-124877682153,3859693884,162283264838,3679170477,9701524854,1226388959,306597491750]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r88,lp587251f200r131,lp587251f200r132,lp587251f200r97,lp587251f200r128,lp587251f200r108,lp587251f200r153,lp587251f200r141],[40,221641434200,54325194000,44228149320,673583505260,1877307065460,1200000000000,129353668720,405639234520,356583436300,84916469220,-277505960340,8577097520,333376389440,9811119672,21558944120,1226388959,735833935400]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r131,lp587251f200r132,lp587251f200r137,lp587251f200r97,lp587251f200r128,lp587251f200r101,lp587251f200r102],[12,66492430260,16297558200,13268444796,243383636628,339710010359,147166699164,360000000000,220750180620,147166711122,263673590269,-70987898512,2573129256,2452777918,125487857598,3679169277,38806100616,6467683236]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r135,lp587251f200r129,lp587251f200r88,lp587251f200r126,lp587251f200r156,lp587251f200r157,lp587251f200r133,lp587251f200r102],[4,22164143420,5432519400,4422814932,81427820347,381881313057,154935284811,27758821149,120000000000,12935366872,3098986309,12131841944,21824951823,145582135328,-27486492742,857709752,1806571127,2155894412]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r84,lp587251f200r129,lp587251f200r88,lp587251f200r126,lp587251f200r130,lp587251f200r156,lp587251f200r157,lp587251f200r137,lp587251f200r133,lp587251f200r102],[12,66492430260,16297558200,13268444796,259382225690,1255622778711,539181525849,360000000000,38806100616,54197109894,38772479376,472349574108,19386251646,-94855423462,2573129256,3098986309,5419713381,6467683236]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r156,lp587251f200r157,lp587251f200r137,lp587251f200r97,lp587251f200r139,lp587251f200r102],[2,11082071710,2716259700,2211407466,52827837028,67860241184,24527783194,60000000000,6467683436,36791696770,24527785187,44967589844,-22051231077,428854876,817592906,20914642933,49055590360,1077947206]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r126,lp587251f200r156,lp587251f200r157,lp587251f200r137,lp587251f200r97,lp587251f200r140,lp587251f200r102],[60,332462151300,81487791000,66342223980,919792969285,4528170532440,2649001435020,1800000000000,194030503080,367916688120,735833555610,2207501206620,-416258920580,12865646280,3986,627439287990,36791674791,32338416180]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r156,lp587251f200r157,lp587251f200r137,lp587251f200r97,lp587251f200r148,lp587251f200r102],[18,99738645390,24446337300,19902667194,181116991092,328672526086,367916819826,540000000000,58209150924,183958499850,220750066683,392444411006,-112613796563,3859693884,2452777118,188231786397,7358338554,9701524854]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r156,lp587251f200r157,lp587251f200r97,lp587251f200r125,lp587251f200r154,lp587251f200r102],[2,11082071710,2716259700,2211407466,101883443388,82168133039,6131942809,60000000000,6467683436,24527785187,6131910809,36791696770,-13875298017,428854876,20914642933,18395840385,1226389359,1077947206]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r156,lp587251f200r157,lp587251f200r137,lp587251f200r97,lp587251f200r127,lp587251f200r102],[30,166231075650,40743895500,33171111990,571667398800,809417358730,367916747910,900000000000,97015251540,478292066010,367916777805,662249950070,-171337797485,6432823140,7358334554,313719643995,7358338554,16169208090]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r156,lp587251f200r157,lp587251f200r137,lp587251f200r97,lp587251f200r128,lp587251f200r102],[12,66492430260,16297558200,13268444796,243383636628,339710010359,147166699164,360000000000,38806100616,220750180620,147166711122,263673590269,-70987898512,2573129256,2452777918,125487857598,3679169277,6467683236]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r135,lp587251f200r129,lp587251f200r88,lp587251f200r126,lp587251f200r158,lp587251f200r159,lp587251f200r133,lp587251f200r102],[4,22164143420,5432519400,4422814932,81427820347,381881313057,154935284811,27758821149,120000000000,12935366872,3098986309,12131841944,21824951823,145582135328,27486492742,857709752,1806571127,2155894412]⟩]
private theorem lp587251f200k11:FQ.allOk 17 lp587251f200c11=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c12:List FQ.C:=[⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r84,lp587251f200r129,lp587251f200r88,lp587251f200r126,lp587251f200r130,lp587251f200r158,lp587251f200r159,lp587251f200r137,lp587251f200r133,lp587251f200r102],[12,66492430260,16297558200,13268444796,259382225690,1255622778711,539181525849,360000000000,38806100616,54197109894,38772479376,472349574108,19386251646,94855423462,2573129256,3098986309,5419713381,6467683236]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r158,lp587251f200r159,lp587251f200r137,lp587251f200r97,lp587251f200r139,lp587251f200r102],[2,11082071710,2716259700,2211407466,52827837028,67860241184,24527783194,60000000000,6467683436,36791696770,24527785187,44967589844,22051231077,428854876,817592906,20914642933,49055590360,1077947206]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r113,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r126,lp587251f200r158,lp587251f200r159,lp587251f200r137,lp587251f200r97,lp587251f200r140,lp587251f200r102],[60,332462151300,81487791000,66342223980,919792969285,4528170532440,2649001435020,1800000000000,194030503080,367916688120,735833555610,2207501206620,416258920580,12865646280,3986,627439287990,36791674791,32338416180]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r158,lp587251f200r159,lp587251f200r137,lp587251f200r97,lp587251f200r148,lp587251f200r102],[18,99738645390,24446337300,19902667194,181116991092,328672526086,367916819826,540000000000,58209150924,183958499850,220750066683,392444411006,112613796563,3859693884,2452777118,188231786397,7358338554,9701524854]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r95,lp587251f200r96,lp587251f200r126,lp587251f200r158,lp587251f200r159,lp587251f200r97,lp587251f200r125,lp587251f200r154,lp587251f200r102],[2,11082071710,2716259700,2211407466,101883443388,82168133039,6131942809,60000000000,6467683436,24527785187,6131910809,36791696770,13875298017,428854876,20914642933,18395840385,1226389359,1077947206]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r158,lp587251f200r159,lp587251f200r137,lp587251f200r97,lp587251f200r127,lp587251f200r102],[30,166231075650,40743895500,33171111990,571667398800,809417358730,367916747910,900000000000,97015251540,478292066010,367916777805,662249950070,171337797485,6432823140,7358334554,313719643995,7358338554,16169208090]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r117,lp587251f200r47,lp587251f200r80,lp587251f200r81,lp587251f200r82,lp587251f200r84,lp587251f200r138,lp587251f200r95,lp587251f200r96,lp587251f200r158,lp587251f200r159,lp587251f200r137,lp587251f200r97,lp587251f200r128,lp587251f200r102],[12,66492430260,16297558200,13268444796,243383636628,339710010359,147166699164,360000000000,38806100616,220750180620,147166711122,263673590269,70987898512,2573129256,2452777918,125487857598,3679169277,6467683236]⟩,⟨[lp587251f200r78,lp587251f200r79,lp587251f200r103,lp587251f200r160,lp587251f200r82,lp587251f200r84,lp587251f200r85,lp587251f200r120,lp587251f200r96,lp587251f200r105,lp587251f200r106,lp587251f200r107,lp587251f200r108,lp587251f200r133,lp587251f200r115,lp587251f200r161,lp587251f200r162,lp587251f200r110],[4,22164143420,5432519400,5419661381,120000000000,12935366872,3098986309,108394299620,21678873524,3236925525,857709752,4422814932,2155894412,1806571127,98321114476,28348870142,9032855635,61979718208]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r101,lp587251f200r165,lp587251f200r166,lp587251f200r167,lp587251f200r97,lp587251f200r168,lp587251f200r169,lp587251f200r170,lp587251f200r171],[2,11082071710,2716259700,2211407466,164838025178,115782486804,60000000000,6467683436,29433342623,60583021574,175782480804,817592906,428854876,45442430113,49055586374,1077947206,49055590360,11073898115]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r80,lp587251f200r172,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r173,lp587251f200r165,lp587251f200r167,lp587251f200r97,lp587251f200r168,lp587251f200r169,lp587251f200r174,lp587251f200r175,lp587251f200r115,lp587251f200r176],[4,5432519400,4422814932,76222249496,71665093284,120000000000,12935366872,49055570374,22164143420,21888911252,857709752,41829285866,26446079464,2155894412,4905557436,71665061284,21888827252,12120335211]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r80,lp587251f200r172,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r173,lp587251f200r101,lp587251f200r165,lp587251f200r167,lp587251f200r97,lp587251f200r168,lp587251f200r169,lp587251f200r174,lp587251f200r115,lp587251f200r171],[2,2716259700,2211407466,38111124748,16000,60000000000,6467683436,24527785187,11082071710,71665061284,10944455626,428854876,20914642933,49055570374,1077947206,2452778718,10944413626,2897965055]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r160,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r118,lp587251f200r95,lp587251f200r119,lp587251f200r173,lp587251f200r101,lp587251f200r165,lp587251f200r131,lp587251f200r177,lp587251f200r168,lp587251f200r92,lp587251f200r178],[6,8148779100,114333374244,179999984000,16000,19403050308,7358336154,92654680720,10839426762,32833176878,33246215130,214995215852,147166741122,-4834205281,1286564628,147166727122,6634222398,3233841618]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r118,lp587251f200r95,lp587251f200r119,lp587251f200r165,lp587251f200r131,lp587251f200r177,lp587251f200r168,lp587251f200r179,lp587251f200r180,lp587251f200r178],[6,8148779100,6634222398,114333374244,179999984000,16000,19403050308,7358336154,92654680720,10839426762,32833176878,147166741122,-4834205281,1286564628,147166727122,214995215852,-33246215130,3233841618]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r118,lp587251f200r95,lp587251f200r119,lp587251f200r165,lp587251f200r131,lp587251f200r177,lp587251f200r168,lp587251f200r181,lp587251f200r182,lp587251f200r178],[6,8148779100,6634222398,114333374244,179999984000,16000,19403050308,7358336154,92654680720,10839426762,32833176878,147166741122,-4834205281,1286564628,147166727122,-203913144142,11082071710,3233841618]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r80,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r118,lp587251f200r95,lp587251f200r119,lp587251f200r165,lp587251f200r131,lp587251f200r177,lp587251f200r168,lp587251f200r183,lp587251f200r184,lp587251f200r178],[6,8148779100,6634222398,114333374244,179999984000,16000,19403050308,7358336154,92654680720,10839426762,32833176878,32833366878,-4834205281,1286564628,147166727122,181749000722,33246215130,3233841618]⟩,⟨[lp587251f200r163,lp587251f200r164,lp587251f200r160,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r118,lp587251f200r95,lp587251f200r119,lp587251f200r173,lp587251f200r101,lp587251f200r165,lp587251f200r185,lp587251f200r186,lp587251f200r91,lp587251f200r178,lp587251f200r168],[6,6634222398,114333374244,179999984000,16000,19403050308,7358336154,92654680720,10839426762,32833176878,33246215130,214995215852,147166741122,8693899165,1286564628,8148779100,3233841618,147166727122]⟩]
private theorem lp587251f200k12:FQ.allOk 17 lp587251f200c12=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c13:List FQ.C:=[⟨[lp587251f200r163,lp587251f200r79,lp587251f200r82,lp587251f200r90,lp587251f200r85,lp587251f200r86,lp587251f200r95,lp587251f200r187,lp587251f200r188,lp587251f200r165,lp587251f200r189,lp587251f200r190,lp587251f200r191,lp587251f200r192,lp587251f200r193,lp587251f200r194,lp587251f200r195,lp587251f200r196],[3,16623107565,90000000000,9701525154,3679168077,10839522762,5419713381,27256191201,8231546397,35487752598,-9668426562,8000,27256103201,56292226761,4074389550,3317111199,643282314,1616920809]⟩]
private theorem lp587251f200k13:FQ.allOk 17 lp587251f200c13=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c14:List FQ.C:=[⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r197,lp587251f200r172,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r95,lp587251f200r173,lp587251f200r165,lp587251f200r167,lp587251f200r97,lp587251f200r168,lp587251f200r169,lp587251f200r175,lp587251f200r176],[4,5432519400,4422814932,169427912752,262633432064,4905557436,110909552772,120000000000,12935366872,4905557436,49055570374,22164143420,26794468688,857709752,41829285866,26446079464,2155894412,52042831540,12120335211]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r197,lp587251f200r172,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r95,lp587251f200r173,lp587251f200r101,lp587251f200r165,lp587251f200r167,lp587251f200r97,lp587251f200r168,lp587251f200r169,lp587251f200r171],[2,2716259700,2211407466,84713956376,131316716032,2452778718,29433360616,60000000000,6467683436,2452778718,24527785187,11082071710,52042831540,13397234344,428854876,20914642933,39244455502,1077947206,445186337]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r197,lp587251f200r172,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r95,lp587251f200r165,lp587251f200r167,lp587251f200r97,lp587251f200r169,lp587251f200r192,lp587251f200r199,lp587251f200r176],[4,22164143420,5432519400,4422814932,1008278086602,934694795041,24527785187,294333454244,120000000000,12935366872,24527785187,49055570374,1054694783041,857709752,41829285866,2155894412,75056302348,19622227751,18731855077]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r197,lp587251f200r172,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r95,lp587251f200r165,lp587251f200r166,lp587251f200r167,lp587251f200r97,lp587251f200r169,lp587251f200r192,lp587251f200r176],[48,265969721040,65190232800,53073779184,3956112522559,2778779607562,5979,1177334120808,1440000000000,155224402464,5979,706400210994,4218779463562,19622227751,10292517024,1090618262922,25870732944,900675628176,28559983414]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r197,lp587251f200r172,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r95,lp587251f200r165,lp587251f200r166,lp587251f200r167,lp587251f200r97,lp587251f200r168,lp587251f200r169,lp587251f200r200,lp587251f200r180],[4,5432519400,4422814932,280886071881,186344993558,3569998425,69551193320,120000000000,12935366872,3569998425,51726688396,306344981558,445186337,857709752,55184875976,57119966828,2155894412,-61347774728,-22164143420]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r197,lp587251f200r172,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r95,lp587251f200r165,lp587251f200r166,lp587251f200r167,lp587251f200r97,lp587251f200r168,lp587251f200r169,lp587251f200r181,lp587251f200r182],[12,16297558200,13268444796,842658215643,559034980674,10709995275,208653579960,360000000000,38806100616,10709995275,155180065188,919034944674,1335559011,2573129256,165554627928,171359900484,6467683236,-161879180764,22164143420]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r197,lp587251f200r172,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r95,lp587251f200r165,lp587251f200r166,lp587251f200r167,lp587251f200r97,lp587251f200r168,lp587251f200r169,lp587251f200r183,lp587251f200r184],[4,5432519400,4422814932,186344993558,280886071881,3569998425,69551193320,120000000000,12935366872,3569998425,51726688396,25458909677,445186337,857709752,55184875976,57119966828,2155894412,39183631308,22164143420]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r80,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r120,lp587251f200r173,lp587251f200r101,lp587251f200r165,lp587251f200r166,lp587251f200r167,lp587251f200r97,lp587251f200r168,lp587251f200r169,lp587251f200r201,lp587251f200r202,lp587251f200r116],[4,5432519400,4422814932,280886071881,120000000000,12935366872,3569998425,69551193320,22164143420,61347774728,25458909677,445186337,857709752,3458187580,57119966828,2155894412,-186344993558,-3569998425,33902183472]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r95,lp587251f200r203,lp587251f200r173,lp587251f200r101,lp587251f200r165,lp587251f200r204,lp587251f200r167,lp587251f200r97,lp587251f200r205,lp587251f200r169],[10,13581298500,11057037330,43388896618,141500341366,250944397626,49055602374,32338417180,12263893590,114139347301,5666385756,55410358550,162103056924,98111174748,10037955912,2144274380,96073636031,147166727122,5389736030]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r90,lp587251f200r85,lp587251f200r198,lp587251f200r118,lp587251f200r203,lp587251f200r120,lp587251f200r173,lp587251f200r101,lp587251f200r165,lp587251f200r167,lp587251f200r206,lp587251f200r168,lp587251f200r169],[18,24446337300,19902667194,664749172481,1054085646857,540000000000,58209150924,3219607475,17048829860,32208995671,26081685495,312980369940,99738645390,436332067596,124581786129,3859693884,1806571127,337173391386,9701524854]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r203,lp587251f200r173,lp587251f200r101,lp587251f200r165,lp587251f200r204,lp587251f200r167,lp587251f200r94,lp587251f200r205,lp587251f200r169],[15,20371947750,16585555995,114139347301,65083344927,98111164748,376416596439,73583403561,48507625770,18395840385,122638925935,83115537825,243154585386,82083417195,15056933868,3216411570,27098566905,220750090683,8084604045]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r160,lp587251f200r47,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r173,lp587251f200r101,lp587251f200r165,lp587251f200r131,lp587251f200r177,lp587251f200r205,lp587251f200r92,lp587251f200r178],[15,20371947750,65083344927,114139347301,98111164748,376416596439,73583403561,48507625770,18395840385,27098566905,122638925935,83115537825,243154585386,147166762122,24706168578,3216411570,220750090683,16585555995,8084604045]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r165,lp587251f200r131,lp587251f200r177,lp587251f200r205,lp587251f200r179,lp587251f200r180,lp587251f200r178],[15,20371947750,16585555995,65083344927,114139347301,98111164748,376416596439,73583403561,48507625770,18395840385,27098566905,122638925935,147166762122,24706168578,3216411570,220750090683,243154585386,-83115537825,8084604045]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r165,lp587251f200r131,lp587251f200r177,lp587251f200r205,lp587251f200r181,lp587251f200r182,lp587251f200r178],[15,20371947750,16585555995,65083344927,114139347301,98111164748,376416596439,73583403561,48507625770,18395840385,27098566905,122638925935,147166762122,24706168578,3216411570,220750090683,-215449406111,27705179275,8084604045]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r165,lp587251f200r131,lp587251f200r177,lp587251f200r205,lp587251f200r183,lp587251f200r184,lp587251f200r178],[15,20371947750,16585555995,65083344927,114139347301,98111164748,376416596439,73583403561,48507625770,18395840385,27098566905,122638925935,147166762122,24706168578,3216411570,220750090683,160039047561,83115537825,8084604045]⟩,⟨[lp587251f200r163,lp587251f200r164,lp587251f200r47,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r173,lp587251f200r101,lp587251f200r165,lp587251f200r207,lp587251f200r186,lp587251f200r156,lp587251f200r91,lp587251f200r178,lp587251f200r205],[42,46439556786,163390144618,196611247382,1079999808000,180000192000,135821352156,51508353078,75875987334,343388992618,232723505910,524632811256,360000258000,130166689854,9005952396,29142745845,57041453700,22636891326,540000240000]⟩]
private theorem lp587251f200k14:FQ.allOk 18 lp587251f200c14=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c15:List FQ.C:=[⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r118,lp587251f200r95,lp587251f200r203,lp587251f200r173,lp587251f200r165,lp587251f200r208,lp587251f200r207,lp587251f200r209,lp587251f200r186,lp587251f200r158,lp587251f200r178],[2,2716259700,2211407466,49840523876,18488918976,60000000000,6467683436,2452778718,34470949712,3613142254,2452778718,11082071710,76036134258,26446079464,12798376038,29433360616,428854876,7803526491,1077947206]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r118,lp587251f200r95,lp587251f200r203,lp587251f200r173,lp587251f200r165,lp587251f200r208,lp587251f200r207,lp587251f200r209,lp587251f200r210,lp587251f200r108,lp587251f200r178],[2,2716259700,2211407466,49840523876,18488918976,60000000000,6467683436,2452778718,34470949712,3613142254,2452778718,11082071710,76036134258,26446079464,12798376038,29433360616,6516961863,428854876,1077947206]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r118,lp587251f200r95,lp587251f200r203,lp587251f200r173,lp587251f200r165,lp587251f200r208,lp587251f200r207,lp587251f200r209,lp587251f200r211,lp587251f200r177,lp587251f200r178],[2,2716259700,2211407466,49840523876,18488918976,60000000000,6467683436,2452778718,34470949712,3613142254,2452778718,11082071710,76036134258,26446079464,12798376038,29433360616,6516961863,428854876,1077947206]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r80,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r118,lp587251f200r95,lp587251f200r119,lp587251f200r101,lp587251f200r165,lp587251f200r189,lp587251f200r91,lp587251f200r212,lp587251f200r213,lp587251f200r214,lp587251f200r215,lp587251f200r216],[6,33246215130,114333374244,179999984000,16000,19403050308,7358336154,92654680720,10839426762,32833176878,181749000722,32833366878,-19336821124,8148779100,6634222398,1286564628,73583363561,73583363561,3233841618]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r80,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r118,lp587251f200r95,lp587251f200r119,lp587251f200r101,lp587251f200r165,lp587251f200r189,lp587251f200r217,lp587251f200r92,lp587251f200r218,lp587251f200r214,lp587251f200r219,lp587251f200r220],[6,33246215130,114333374244,179999984000,16000,19403050308,7358336154,92654680720,10839426762,32833176878,181749000722,32833366878,-19336821124,8148779100,6634222398,1286564628,73583363561,73583363561,3233841618]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r80,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r118,lp587251f200r95,lp587251f200r119,lp587251f200r165,lp587251f200r189,lp587251f200r192,lp587251f200r217,lp587251f200r221,lp587251f200r195,lp587251f200r214,lp587251f200r222,lp587251f200r223],[6,33246215130,114333374244,179999984000,16000,19403050308,7358336154,92654680720,10839426762,32833176878,32833366878,-19336821124,112584453522,8148779100,6634222398,1286564628,73583363561,73583363561,3233841618]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r95,lp587251f200r203,lp587251f200r101,lp587251f200r165,lp587251f200r224,lp587251f200r225,lp587251f200r226,lp587251f200r156,lp587251f200r91,lp587251f200r227,lp587251f200r178],[9,49869322695,9951333597,682219510629,125487713598,26491860610,29104575462,11037504231,16259140143,62743928799,200119316705,171004120012,121754069695,260239720421,-184497998494,66871645231,12223168650,1929846942,4850762427]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r101,lp587251f200r165,lp587251f200r224,lp587251f200r226,lp587251f200r228,lp587251f200r102,lp587251f200r220],[15,83115537825,20371947750,16585555995,114139347301,33027819821,311333251512,8500058634,48507625770,18395840385,27098566905,122638925935,160039047561,147166762122,65083344927,-220750090683,24706168578,3216411570,8084604045]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r47,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r101,lp587251f200r165,lp587251f200r224,lp587251f200r226,lp587251f200r229,lp587251f200r91,lp587251f200r212,lp587251f200r230,lp587251f200r223],[15,83115537825,114139347301,33027819821,311333251512,8500058634,48507625770,18395840385,27098566905,122638925935,160039047561,147166762122,65083344927,-220750090683,24706168578,20371947750,16585555995,3216411570,8084604045]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r47,lp587251f200r197,lp587251f200r82,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r101,lp587251f200r165,lp587251f200r224,lp587251f200r226,lp587251f200r231,lp587251f200r92,lp587251f200r232,lp587251f200r216,lp587251f200r233],[6,33246215130,8148779100,49055762374,10944445626,119999936000,19403050308,7358336154,10839426762,49055570374,67415642478,60000046000,30000032000,-90000048000,10165802719,6634222398,1286564628,3233841618,2833352878]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r113,lp587251f200r9,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r95,lp587251f200r203,lp587251f200r165,lp587251f200r226,lp587251f200r192,lp587251f200r231,lp587251f200r92,lp587251f200r232,lp587251f200r216,lp587251f200r234],[9,49869322695,12223168650,41829549866,81768069603,249085333067,20914666933,29104575462,11037504231,16259140143,62743928799,123597376469,-62743928799,43388822685,3206013545,9951333597,1929846942,4850762427,116176876018]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r113,lp587251f200r9,lp587251f200r197,lp587251f200r82,lp587251f200r90,lp587251f200r87,lp587251f200r203,lp587251f200r101,lp587251f200r226,lp587251f200r235,lp587251f200r91,lp587251f200r108,lp587251f200r236,lp587251f200r178,lp587251f200r237,lp587251f200r238],[2,11082071710,2211407466,23208349216,117733384464,99430634684,60000000000,6467683436,143076253570,59999994000,256805319014,-147166735094,-26139191607,2716259700,428854876,2452778718,1077947206,6197972618,294333474174]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r47,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r165,lp587251f200r239,lp587251f200r226,lp587251f200r192,lp587251f200r235,lp587251f200r91,lp587251f200r108,lp587251f200r236,lp587251f200r178,lp587251f200r116,lp587251f200r237,lp587251f200r240],[354,1961526692670,391419121482,1230862866836,10620000000000,1144779968172,103963943672,11850861804836,8158839768292,26231372695618,26469869075866,-3794925365063,480777966900,75907313052,330177889414,190796655462,6743427819454,681185378698,5173129174714]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r87,lp587251f200r203,lp587251f200r165,lp587251f200r226,lp587251f200r192,lp587251f200r235,lp587251f200r91,lp587251f200r108,lp587251f200r236,lp587251f200r178,lp587251f200r241,lp587251f200r242,lp587251f200r243],[166,919811951930,183546819678,4980000000000,536817725188,140941733680,7505867428326,3617473451792,1362526050208,5449636127000,14014108801442,-1042019033941,225449555100,35594954708,62638899914,89469618098,49335207426,8612973345542,13154339662042]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r47,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r165,lp587251f200r239,lp587251f200r226,lp587251f200r192,lp587251f200r235,lp587251f200r91,lp587251f200r108,lp587251f200r178,lp587251f200r116,lp587251f200r241,lp587251f200r244,lp587251f200r245],[2,11082071710,2211407466,65091728625,60000000000,6467683436,2452778718,125091722625,16351862789,29433360616,30987421250,-6516961863,2716259700,428854876,1077947206,41829285866,3613142254,22075006469,95342625492]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r80,lp587251f200r82,lp587251f200r90,lp587251f200r239,lp587251f200r226,lp587251f200r192,lp587251f200r235,lp587251f200r91,lp587251f200r108,lp587251f200r236,lp587251f200r178,lp587251f200r246,lp587251f200r116,lp587251f200r247,lp587251f200r115,lp587251f200r248],[6,33246215130,6634222398,51508383078,180000000000,19403050308,134902845490,441500217240,455973506042,-78417574821,8148779100,1286564628,7358336154,3233841618,73583349582,110771185290,18593917854,128491598922,278111242720]⟩]
private theorem lp587251f200k15:FQ.allOk 18 lp587251f200c15=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c16:List FQ.C:=[⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r165,lp587251f200r226,lp587251f200r192,lp587251f200r235,lp587251f200r91,lp587251f200r108,lp587251f200r236,lp587251f200r178,lp587251f200r116,lp587251f200r244,lp587251f200r249,lp587251f200r250,lp587251f200r115],[664,3679247807720,734187278712,19920000000000,2147270900752,563766934720,5450104200832,-4510134816084,3439076557600,2409093695257,901798220400,142379818832,250555599656,357878472392,13386211708200,6326679749084,197340829704,26308679324084,14469893807168]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r47,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r118,lp587251f200r165,lp587251f200r239,lp587251f200r226,lp587251f200r192,lp587251f200r235,lp587251f200r91,lp587251f200r108,lp587251f200r236,lp587251f200r178,lp587251f200r251,lp587251f200r252],[32,177313147360,35382519456,211072233887,960000000000,103482934976,24791890472,640363435824,1171072137887,365415647341,1164657082624,1468101994668,-219891941936,43460155200,6861678016,14452569016,17247155296,28644594951,533490464978]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r226,lp587251f200r192,lp587251f200r235,lp587251f200r91,lp587251f200r108,lp587251f200r97,lp587251f200r253,lp587251f200r254,lp587251f200r178,lp587251f200r255],[10,55410358550,11057037330,681111437480,1760334291708,2060334261708,300000000000,32338417180,122638925935,1226389499350,2640419754570,-498612805875,13581298500,2144274380,104573214665,735833715610,49055578374,5389736030,85847263158]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r165,lp587251f200r226,lp587251f200r192,lp587251f200r235,lp587251f200r91,lp587251f200r108,lp587251f200r97,lp587251f200r253,lp587251f200r254,lp587251f200r178,lp587251f200r246,lp587251f200r115,lp587251f200r242],[4,22164143420,4422814932,120000000000,12935366872,49055570374,103016694156,69337538079,213731378506,-27750596034,5432519400,857709752,41829285866,28773642641,2452778718,2155894412,109901425545,16983293844,16036108258]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r80,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r226,lp587251f200r192,lp587251f200r235,lp587251f200r91,lp587251f200r108,lp587251f200r97,lp587251f200r253,lp587251f200r256,lp587251f200r178,lp587251f200r257,lp587251f200r115,lp587251f200r244],[6,33246215130,6634222398,10814805664,180000000000,19403050308,73583355561,-49055554374,14473344774,-4834213281,8148779100,1286564628,62743928799,43648190542,5407411832,3233841618,7358336154,163777764504,98111156748]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r80,lp587251f200r82,lp587251f200r90,lp587251f200r99,lp587251f200r165,lp587251f200r226,lp587251f200r258,lp587251f200r192,lp587251f200r235,lp587251f200r91,lp587251f200r108,lp587251f200r254,lp587251f200r178,lp587251f200r201,lp587251f200r202,lp587251f200r116],[2,11082071710,2211407466,73267617030,60000000000,6467683436,3613142254,10944455626,16351864782,32703725578,70231880738,-13875298017,2716259700,428854876,1226389359,1077947206,-155026980968,4087971192,49055570374]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r160,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r239,lp587251f200r226,lp587251f200r259,lp587251f200r192,lp587251f200r235,lp587251f200r91,lp587251f200r108,lp587251f200r97,lp587251f200r260,lp587251f200r261,lp587251f200r178,lp587251f200r115],[2,11082071710,2211407466,141945426134,60000000000,6467683436,24527785187,28615750400,73583357610,3986,70231880738,-13875298017,2716259700,428854876,20914642933,44150021924,1226389359,1077947206,128677803104]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r165,lp587251f200r239,lp587251f200r226,lp587251f200r192,lp587251f200r235,lp587251f200r91,lp587251f200r108,lp587251f200r97,lp587251f200r262,lp587251f200r263,lp587251f200r178],[2,11082071710,2211407466,175466764956,40563900790,60000000000,6467683436,24527785187,194902858166,61319470626,171694522274,135639313218,-26139191607,2716259700,428854876,20914642933,24527783194,2452778718,1077947206]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r165,lp587251f200r239,lp587251f200r226,lp587251f200r192,lp587251f200r235,lp587251f200r91,lp587251f200r108,lp587251f200r97,lp587251f200r262,lp587251f200r263,lp587251f200r178],[2,11082071710,2211407466,40563900790,175466764956,60000000000,6467683436,24527785187,235466758956,61319470626,171694522274,135639313218,-26139191607,2716259700,428854876,20914642933,24527783194,2452778718,1077947206]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r203,lp587251f200r165,lp587251f200r239,lp587251f200r226,lp587251f200r258,lp587251f200r192,lp587251f200r211,lp587251f200r264,lp587251f200r236,lp587251f200r178],[12,66492430260,16297558200,13268444796,474307270053,266745232489,360000000000,38806100616,9296958927,80045429478,241710525590,139648266002,375294894360,61451511624,417165631756,82459478226,2573129256,5419713381,6467683236]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r165,lp587251f200r226,lp587251f200r258,lp587251f200r192,lp587251f200r211,lp587251f200r264,lp587251f200r97,lp587251f200r256,lp587251f200r254,lp587251f200r178],[2,11082071710,2716259700,2211407466,146851038584,69179645838,60000000000,6467683436,24527785187,19120398010,16351864782,28615754386,70231880738,13875298017,428854876,20914642933,4087971192,1226389359,1077947206]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r165,lp587251f200r239,lp587251f200r226,lp587251f200r259,lp587251f200r192,lp587251f200r211,lp587251f200r264,lp587251f200r97,lp587251f200r260,lp587251f200r261,lp587251f200r178],[6,33246215130,8148779100,6634222398,297158475298,180000000000,19403050308,73583355561,257355606208,85847251200,220750072830,11958,210695642214,41625894051,1286564628,62743928799,3772262668,3679168077,3233841618]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r165,lp587251f200r239,lp587251f200r226,lp587251f200r192,lp587251f200r211,lp587251f200r264,lp587251f200r97,lp587251f200r262,lp587251f200r263,lp587251f200r178],[2,11082071710,2716259700,2211407466,175466764956,40563900790,60000000000,6467683436,24527785187,194902858166,61319470626,171694522274,135639313218,26139191607,428854876,20914642933,24527783194,2452778718,1077947206]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r165,lp587251f200r239,lp587251f200r226,lp587251f200r192,lp587251f200r211,lp587251f200r264,lp587251f200r97,lp587251f200r262,lp587251f200r263,lp587251f200r178],[2,11082071710,2716259700,2211407466,40563900790,175466764956,60000000000,6467683436,24527785187,235466758956,61319470626,171694522274,135639313218,26139191607,428854876,20914642933,24527783194,2452778718,1077947206]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r90,lp587251f200r198,lp587251f200r203,lp587251f200r165,lp587251f200r239,lp587251f200r226,lp587251f200r258,lp587251f200r192,lp587251f200r177,lp587251f200r265,lp587251f200r236,lp587251f200r178],[12,66492430260,16297558200,13268444796,474307270053,266745232489,360000000000,38806100616,9296958927,80045429478,241710525590,139648266002,375294894360,61451511624,417165631756,2573129256,82459478226,5419713381,6467683236]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r165,lp587251f200r226,lp587251f200r258,lp587251f200r192,lp587251f200r177,lp587251f200r265,lp587251f200r97,lp587251f200r256,lp587251f200r254,lp587251f200r178],[2,11082071710,2716259700,2211407466,146851038584,69179645838,60000000000,6467683436,24527785187,19120398010,16351864782,28615754386,70231880738,428854876,13875298017,20914642933,4087971192,1226389359,1077947206]⟩]
private theorem lp587251f200k16:FQ.allOk 18 lp587251f200c16=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c17:List FQ.C:=[⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r165,lp587251f200r239,lp587251f200r226,lp587251f200r259,lp587251f200r192,lp587251f200r177,lp587251f200r265,lp587251f200r97,lp587251f200r260,lp587251f200r261,lp587251f200r178],[6,33246215130,8148779100,6634222398,297158475298,180000000000,19403050308,73583355561,257355606208,85847251200,220750072830,11958,210695642214,1286564628,41625894051,62743928799,3772262668,3679168077,3233841618]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r165,lp587251f200r239,lp587251f200r226,lp587251f200r192,lp587251f200r177,lp587251f200r265,lp587251f200r97,lp587251f200r262,lp587251f200r263,lp587251f200r178],[2,11082071710,2716259700,2211407466,175466764956,40563900790,60000000000,6467683436,24527785187,194902858166,61319470626,171694522274,135639313218,428854876,26139191607,20914642933,24527783194,2452778718,1077947206]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r107,lp587251f200r164,lp587251f200r160,lp587251f200r47,lp587251f200r82,lp587251f200r90,lp587251f200r95,lp587251f200r165,lp587251f200r239,lp587251f200r226,lp587251f200r192,lp587251f200r177,lp587251f200r265,lp587251f200r97,lp587251f200r262,lp587251f200r263,lp587251f200r178],[2,11082071710,2716259700,2211407466,40563900790,175466764956,60000000000,6467683436,24527785187,235466758956,61319470626,171694522274,135639313218,428854876,26139191607,20914642933,24527783194,2452778718,1077947206]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r197,lp587251f200r82,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r165,lp587251f200r224,lp587251f200r226,lp587251f200r258,lp587251f200r200,lp587251f200r180,lp587251f200r230,lp587251f200r266],[3,4074389550,3317111199,45886960133,4888299894,1611396427,80331573438,9701525154,3679168077,5419713381,24527785187,21250896720,4834213281,-30973394895,16470779052,-22277670594,-16623107565,643282314,1616920809]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r197,lp587251f200r82,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r165,lp587251f200r224,lp587251f200r226,lp587251f200r258,lp587251f200r181,lp587251f200r182,lp587251f200r230,lp587251f200r266],[3,4074389550,3317111199,45886960133,4888299894,1611396427,80331573438,9701525154,3679168077,5419713381,24527785187,21250896720,4834213281,-30973394895,16470779052,-16736634739,5541035855,643282314,1616920809]⟩,⟨[lp587251f200r163,lp587251f200r107,lp587251f200r164,lp587251f200r47,lp587251f200r80,lp587251f200r197,lp587251f200r82,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r165,lp587251f200r224,lp587251f200r226,lp587251f200r258,lp587251f200r183,lp587251f200r184,lp587251f200r230,lp587251f200r266],[3,4074389550,3317111199,45886960133,4888299894,1611396427,80331573438,9701525154,3679168077,5419713381,24527785187,21250896720,4834213281,-30973394895,16470779052,5654563029,16623107565,643282314,1616920809]⟩]
private theorem lp587251f200k17:FQ.allOk 18 lp587251f200c17=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c18:List FQ.C:=[⟨[lp587251f200r163,lp587251f200r79,lp587251f200r47,lp587251f200r80,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r101,lp587251f200r165,lp587251f200r189,lp587251f200r91,lp587251f200r212,lp587251f200r213,lp587251f200r267,lp587251f200r268,lp587251f200r216],[60,332462151300,456557389204,260333379708,392444658992,1505666385756,294333614244,194030503080,73583361540,108394267620,490555703740,640156190244,328333668780,395298697248,81487791000,66342223980,12865646280,220750090683,220750090683,32338416180]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r47,lp587251f200r80,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r101,lp587251f200r165,lp587251f200r189,lp587251f200r217,lp587251f200r92,lp587251f200r218,lp587251f200r267,lp587251f200r269,lp587251f200r220],[60,332462151300,456557389204,260333379708,392444658992,1505666385756,294333614244,194030503080,73583361540,108394267620,490555703740,640156190244,328333668780,395298697248,81487791000,66342223980,12865646280,220750090683,220750090683,32338416180]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r47,lp587251f200r80,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r101,lp587251f200r165,lp587251f200r189,lp587251f200r217,lp587251f200r221,lp587251f200r195,lp587251f200r267,lp587251f200r270,lp587251f200r223],[60,332462151300,456557389204,260333379708,392444658992,1505666385756,294333614244,194030503080,73583361540,108394267620,490555703740,640156190244,328333668780,395298697248,81487791000,66342223980,12865646280,220750090683,220750090683,32338416180]⟩,⟨[lp587251f200r163,lp587251f200r79,lp587251f200r81,lp587251f200r82,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r86,lp587251f200r87,lp587251f200r203,lp587251f200r120,lp587251f200r101,lp587251f200r165,lp587251f200r190,lp587251f200r191,lp587251f200r271,lp587251f200r272,lp587251f200r195,lp587251f200r267,lp587251f200r196],[3,16623107565,5765630442,90000000000,9701525154,3679168077,5419713381,13149334557,24783079989,29566002996,9668426562,2839779231,29566017996,6632533478,2168918048,4074389550,3317111199,643282314,7391500749,1616920809]⟩,⟨[lp587251f200r163,lp587251f200r80,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r118,lp587251f200r95,lp587251f200r119,lp587251f200r173,lp587251f200r165,lp587251f200r189,lp587251f200r273,lp587251f200r274,lp587251f200r179,lp587251f200r275,lp587251f200r276,lp587251f200r214,lp587251f200r222,lp587251f200r277],[6,114333374244,179999984000,16000,19403050308,7358336154,92654680720,10839426762,32833176878,33246215130,32833366878,-19336821124,8148779100,6634222398,21103276080,3233841618,1286564628,69723669677,48472984943,3859693884]⟩,⟨[lp587251f200r163,lp587251f200r82,lp587251f200r90,lp587251f200r85,lp587251f200r86,lp587251f200r95,lp587251f200r187,lp587251f200r188,lp587251f200r165,lp587251f200r189,lp587251f200r190,lp587251f200r191,lp587251f200r274,lp587251f200r179,lp587251f200r275,lp587251f200r276,lp587251f200r278,lp587251f200r279,lp587251f200r277,lp587251f200r180],[3,90000000000,9701525154,3679168077,3120134994,5419713381,15677109549,31389709701,50926528134,-9668426562,8000,19536715433,3317111199,10551638040,1616920809,643282314,4074389550,6550952817,1929846942,-16623107565]⟩,⟨[lp587251f200r163,lp587251f200r82,lp587251f200r90,lp587251f200r85,lp587251f200r86,lp587251f200r95,lp587251f200r187,lp587251f200r188,lp587251f200r165,lp587251f200r189,lp587251f200r190,lp587251f200r191,lp587251f200r274,lp587251f200r275,lp587251f200r276,lp587251f200r278,lp587251f200r279,lp587251f200r277,lp587251f200r181,lp587251f200r182],[3,90000000000,9701525154,3679168077,3120134994,5419713381,15677109549,31389709701,50926528134,-9668426562,8000,19536715433,3317111199,1616920809,643282314,4074389550,6550952817,1929846942,-5010602185,5541035855]⟩,⟨[lp587251f200r163,lp587251f200r82,lp587251f200r90,lp587251f200r85,lp587251f200r86,lp587251f200r95,lp587251f200r187,lp587251f200r188,lp587251f200r173,lp587251f200r165,lp587251f200r189,lp587251f200r190,lp587251f200r191,lp587251f200r274,lp587251f200r275,lp587251f200r276,lp587251f200r278,lp587251f200r279,lp587251f200r277,lp587251f200r184],[3,90000000000,9701525154,3679168077,3120134994,5419713381,15677109549,31389709701,6071469525,50926528134,-9668426562,8000,19536715433,3317111199,1616920809,643282314,4074389550,6550952817,1929846942,10551638040]⟩]
private theorem lp587251f200k18:FQ.allOk 19 lp587251f200c18=true:=by decide +kernel
@[reducible] private noncomputable def lp587251f200c19:List FQ.C:=[⟨[lp587251f200r163,lp587251f200r47,lp587251f200r80,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r173,lp587251f200r165,lp587251f200r189,lp587251f200r91,lp587251f200r271,lp587251f200r272,lp587251f200r179,lp587251f200r280,lp587251f200r281,lp587251f200r267,lp587251f200r282],[60,456557389204,260333379708,392444658992,1505666385756,294333614244,194030503080,73583361540,108394267620,490555703740,332462151300,328333668780,395298697248,30353695497,51134095503,66342223980,972618341544,32338416180,12865646280,182153151843,38596938840]⟩,⟨[lp587251f200r163,lp587251f200r47,lp587251f200r80,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r173,lp587251f200r165,lp587251f200r189,lp587251f200r271,lp587251f200r272,lp587251f200r283,lp587251f200r179,lp587251f200r280,lp587251f200r281,lp587251f200r267,lp587251f200r284],[42,307448694244,218657800392,238286826698,1066107948228,193892051772,135821352156,51508353078,75875987334,343388992618,232723505910,229833568146,252426131676,57041453700,43103718477,3335838309,729398751876,22636891326,9005952396,145418954829,30353695497]⟩,⟨[lp587251f200r163,lp587251f200r47,lp587251f200r80,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r99,lp587251f200r203,lp587251f200r173,lp587251f200r165,lp587251f200r189,lp587251f200r271,lp587251f200r272,lp587251f200r179,lp587251f200r285,lp587251f200r276,lp587251f200r284,lp587251f200r286,lp587251f200r267],[6,41079320672,39762592716,25515211154,155143056824,24856943176,19403050308,7358336154,10839426762,49055570374,33246215130,32833366878,30377033228,8148779100,6634222398,95674057608,3233841618,1286564628,11441045621,4973362385,18642695382]⟩,⟨[lp587251f200r163,lp587251f200r47,lp587251f200r197,lp587251f200r82,lp587251f200r83,lp587251f200r90,lp587251f200r85,lp587251f200r86,lp587251f200r95,lp587251f200r203,lp587251f200r173,lp587251f200r165,lp587251f200r189,lp587251f200r190,lp587251f200r271,lp587251f200r272,lp587251f200r179,lp587251f200r285,lp587251f200r276,lp587251f200r287,lp587251f200r267],[3,8486267345,16370747831,80572323296,9427676704,9701525154,3679168077,11441045621,5419713381,20914642933,16623107565,27857729060,9186926846,3000794884,4074389550,3317111199,47837028804,1616920809,643282314,3233841618,9321347691]⟩]
private theorem lp587251f200k19:FQ.allOk 20 lp587251f200c19=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x232:MixRules62 .aux 256 ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ 538973603:=by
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp587251f200k7 0 ζ h.q.hc h.q.hv.2 h.q.hr h.bi h.so h.cz h.pay.pos re un ezr z0x0 z0x1 z0x2 z0x3 d0x3 d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp587251f200k7 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 z0x3 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp587251f200k7 2 ζ h.q.hc h.q.hv.1 h.q.hr h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3 d0x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos ut ez ezr z0x0 z0x1 z0x2 z0x3 d0x3 d1x0 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos ut ez ezr z0x0 z0x1 z0x2 z0x3 d0x3 d1x0 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos ut ez ezr z0x0 z0x1 z0x2 z0x3 d0x3 d1x0 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 1 ζ h.q.hc h.bi h.so h.cz h.pay.pos ut ez erz z0x0 z0x1 z0x2 z0x3 d0x3 d1x0 d1x1 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 2 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 z0x3 d0x3 d1x0 d1x1 d1x2 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp587251f200k7 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp587251f200k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp587251f200k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (130) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av ezr erz az z0x0 z0x1 d1x1 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp587251f200k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.floor ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut z0x0 z0x1 d1x0 d2x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ez ezr z0x0 z0x1 d1x0 d2x1 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp587251f200k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp587251f200k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp587251f200k6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp587251f200k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp587251f200k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp587251f200k6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp587251f200k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp587251f200k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp587251f200k4 0 h.q.hv.1 ez kwz z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp587251f200k7 4 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pos ut ez kz z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (FQ.f5 lp587251f200k3 0 h.q.he.2 h.q.hv.1 z0x0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp587251f200k7 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d2x1 d3x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp587251f200k4 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp587251f200k7 6 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.so h.cz h.pay.pos ez z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp587251f200k4 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 7 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.pos uk ez z0x0 z0x1 d0x1 d0x2 d1x1 d2x0 d3x0 d3x2 d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact False.elim (FQ.f1 lp587251f200k0 0 d1x0 d2x4)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp587251f200k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.pay.pos um ut uv uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp587251f200k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pos um ut uv uk ez kwz z0x1 d0x0 d0x1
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
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·rcases step53 p (10189) with d3x0|d3x0
      ·rcases step53 w (-2566) with d4x0|d4x0
       ·exact False.elim (FQ.f7 lp587251f200k5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.pay.floor ie d3x0 d4x0)
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 0 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut cm ie z0x1 d0x0 d1x0 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 1 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut cm hg ie z0x1 d0x0 d1x0 d2x1 d5x0
      ·rcases step53 w (-2566) with d4x0|d4x0
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases step53 p (10193) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut ie z0x1 d0x0 d2x1 d5x0 d6x0 d7x0
          ·exact False.elim (FQ.f8 lp587251f200k6 3 h.q.hv.1 h.q.hv.2 ut lf d0x0 d4x0 d6x0 d7x0)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut ie lf z0x1 d0x0 d2x1 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut hg ie lf z0x1 d0x0 d1x0 d2x1 d4x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut ie lf z0x1 d0x0 d1x0 d2x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut ie lf z0x1 d0x0 d1x0 d2x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 6 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut ie lf z0x1 d0x0 d1x0 d2x1 d5x0 d5x1
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 9 ζ h.q.hL h.q.hX h.q.hv.2 h.q.hK h.bi h.cz ut cm ie z0x1 d0x0 d1x0 d2x1 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 10 ζ h.q.hL h.q.hX h.q.hv.2 h.q.hK h.bi h.cz ut cm hg ie z0x1 d0x0 d1x0 d2x1 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 7 ζ h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.floor uk cm hg ie lf z0x1 d0x0 d1x0 d2x1 d5x0 d5x1 d5x5
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.ha h.bi h.so h.cz h.pay.pos ut av cm hg ie z0x0 z0x1 d0x0 d1x0 d2x1
   ·rcases hf with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 9 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.floor um av uk cm hg ie z0x1 d0x2 d1x0 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 10 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos av cm hg ie z0x0 z0x1 d0x0 d1x0 d2x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 11 ζ h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp587251f200k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 12 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 13 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 14 ζ h.q.hL h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 11 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp587251f200k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp587251f200k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k12 15 ζ h.q.hX h.q.he.2 h.bi h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x2 d0x1 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k14 15 ζ h.q.hX h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie her z0x2 d0x0 d0x1 d1x2 d2x0
    ·exact False.elim (FQ.f3 lp587251f200k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp587251f200k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor um ut av cm ie gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor um ut av cm ie gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor um ut av cm ie gr her hw z0x0 z0x1 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp587251f200k18 0 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hk hL hX wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 3 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp587251f200k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp587251f200k18 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 4 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp587251f200k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp587251f200k18 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 5 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv ie hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp587251f200k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp587251f200k18 3 ζ h.q.hc h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 re un av uk hg ie hs rv lmu xmu wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp587251f200k13 0 ζ h.q.hc h.bi h.cz h.pay.pos re ut ur ue ie hk hs rv g0x0 wax0 wax1 wax2 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp587251f200k19 0 ζ h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hk hL lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp587251f200k19 1 ζ h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hk lmu2 xmu2 xmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp587251f200k19 2 ζ h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp587251f200k18 4 ζ h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv cm ie hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp587251f200k19 3 ζ h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos re ut av cm ie hk hs lmu xmu g0x0 y2 y d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lp587251f200k0 2 g0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp587251f200k18 5 ζ h.bi h.cz h.pay.pos re ut ur ue ie hk hs rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp587251f200k18 6 ζ h.bi h.cz h.pay.pos re ut ur ue ie hk hs rv xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp587251f200k18 7 ζ h.bi h.cz h.pay.pos re ut ur ue cm ie hk hs rv xmu2 y2 y d1x0 d1x1 d2x0 d3x1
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
   ·exact False.elim (FQ.f8 lp587251f200k6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp587251f200k6 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 6 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la high.eq wax0 wax1 d0x1
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 8 ζ h.q.hc h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la high.eq wax0 wax1 wax2 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg ie la high.eq wax0 wax1 wax2 d0x2 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp587251f200k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lp587251f200k4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d3x0)
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases splitGap53 h.modT (by decide) (87) with d5x0|d5x0
         ·rcases step53 w (341) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.cz un av hg high.eq wax0 wax1 wax2 d1x1 d2x2 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 12 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d6x0
         ·rcases step53 a (0) with d6x0|d6x0
          ·rcases step53 r (170) with d7x0|d7x0
           ·exact False.elim (FQ.f6 lp587251f200k4 2 h.q.hv.1 h.q.ha hg ie lm d3x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 13 ζ h.q.hc h.q.hX h.bi h.cz h.pay.floor un av ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.modT (by decide) (88) with d7x0|d7x0
           ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
            ·rcases step53 e (0) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 14 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 wax2 d2x2 d4x0 d5x0 d6x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k15 15 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d7x0 d8x0 d9x0
            ·exact False.elim (FQ.f2 lp587251f200k1 3 un d5x0 d8x4)
           ·rcases step53 k (212) with d8x0|d8x0
            ·exact False.elim (FQ.f8 lp587251f200k6 6 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d8x0)
            ·rcases h.vCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4,d9x5⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 0 ζ h.q.hc h.q.hX h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d6x0 d7x0 d8x0 d9x0
             ·exact False.elim (FQ.f2 lp587251f200k1 4 un d7x0 d9x4)
        ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lp587251f200k4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d4x2 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 1 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x2 d5x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp587251f200k4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases step53 p (798) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 a (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 3 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 4 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d1x2 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 5 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d4x0 d4x1 d4x5
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 6 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0
      ·exact False.elim (FQ.f6 lp587251f200k4 4 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 7 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp587251f200k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp587251f200k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k16 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k17 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k17 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k17 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k17 3 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av ie la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k17 4 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av ie la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp587251f200k17 5 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av ie la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x232

section ProofsLocalPay71PriceProofG25663x178
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp9d0303b609r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp9d0303b609r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp9d0303b609r2:FQ.R:=.le (.mul (2) (.k 1024)) (.v 0)
private noncomputable def lp9d0303b609r3:FQ.R:=.eq (.v 0) (.k 1024)
private noncomputable def lp9d0303b609r4:FQ.R:=.le (.k 1024) (.v 0)
private noncomputable def lp9d0303b609r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp9d0303b609r6:FQ.R:=.le (.v 1) (.k 1024)
private noncomputable def lp9d0303b609r7:FQ.R:=.le (.v 1) (.mul (2) (.k 1024))
private noncomputable def lp9d0303b609r8:FQ.R:=.le (.v 1) (.mul (3) (.k 1024))
private noncomputable def lp9d0303b609r9:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp9d0303b609r10:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp9d0303b609r11:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp9d0303b609r12:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp9d0303b609r13:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp9d0303b609r14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp9d0303b609r15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp9d0303b609r16:FQ.R:=.le (.mul (2) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp9d0303b609r17:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 1024)
private noncomputable def lp9d0303b609r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 1024))
private noncomputable def lp9d0303b609r19:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp9d0303b609r20:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lp9d0303b609r21:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (6) (.k 1024))
private noncomputable def lp9d0303b609r22:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def lp9d0303b609r23:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 4)
private noncomputable def lp9d0303b609r24:FQ.R:=.le (.v 3) (.k 684)
private noncomputable def lp9d0303b609r25:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp9d0303b609r26:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp9d0303b609r27:FQ.R:=.le (.k 1024) (.v 3)
private noncomputable def lp9d0303b609r28:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lp9d0303b609r29:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lp9d0303b609r30:FQ.R:=.le (.v 5) (.k 682)
private noncomputable def lp9d0303b609r31:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp9d0303b609r32:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp9d0303b609r33:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp9d0303b609r34:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp9d0303b609r35:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp9d0303b609r36:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp9d0303b609r37:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp9d0303b609r38:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp9d0303b609r39:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp9d0303b609r40:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp9d0303b609r41:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lp9d0303b609r42:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lp9d0303b609r43:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def lp9d0303b609r44:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lp9d0303b609r45:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp9d0303b609r46:FQ.R:=.le (.v 6) (.k 684)
private noncomputable def lp9d0303b609r47:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lp9d0303b609r48:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lp9d0303b609r49:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lp9d0303b609r50:FQ.R:=.le (.v 4) (.k 682)
private noncomputable def lp9d0303b609r51:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lp9d0303b609r52:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lp9d0303b609r53:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lp9d0303b609r54:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp9d0303b609r55:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp9d0303b609r56:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp9d0303b609r57:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp9d0303b609r58:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp9d0303b609r59:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp9d0303b609r60:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 1024)
private noncomputable def lp9d0303b609r61:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp9d0303b609r62:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 1024))
private noncomputable def lp9d0303b609r63:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp9d0303b609r64:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp9d0303b609r65:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def lp9d0303b609r66:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp9d0303b609r67:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp9d0303b609r68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 1024))
private noncomputable def lp9d0303b609r69:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 1024))
private noncomputable def lp9d0303b609r70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 1024))
private noncomputable def lp9d0303b609r71:FQ.R:=.le (.v 7) (.k 716)
private noncomputable def lp9d0303b609r72:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lp9d0303b609r73:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lp9d0303b609r74:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp9d0303b609r75:FQ.R:=.eq (.v 6) (.k 1024)
private noncomputable def lp9d0303b609r76:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul (6) (.k 1024))
private noncomputable def lp9d0303b609r77:FQ.R:=.le (.sub (.v 7) (.v 4)) (.mul (2) (.k 341))
private noncomputable def lp9d0303b609r78:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 7)
private noncomputable def lp9d0303b609r79:FQ.R:=.le (.v 5) (.k 1310)
private noncomputable def lp9d0303b609r80:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp9d0303b609r81:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp9d0303b609r82:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp9d0303b609r83:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp9d0303b609r84:FQ.R:=.eq (.v 4) (.k 1024)
private noncomputable def lp9d0303b609r85:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 1024))
private noncomputable def lp9d0303b609r86:FQ.R:=.le (.v 7) (.k 852)
private noncomputable def lp9d0303b609r87:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp9d0303b609r88:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lp9d0303b609r89:FQ.R:=.eq (.v 2) (.k 1024)
private noncomputable def lp9d0303b609r90:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 1024))
private noncomputable def lp9d0303b609r91:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def lp9d0303b609r92:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp9d0303b609r93:FQ.R:=.le (.v 6) (.k 853)
private noncomputable def lp9d0303b609r94:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp9d0303b609r95:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 1024))
private noncomputable def lp9d0303b609r96:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 358))
private noncomputable def lp9d0303b609r97:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp9d0303b609r98:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp9d0303b609r99:FQ.R:=.le (.k 1024) (.v 5)
private noncomputable def lp9d0303b609r100:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lp9d0303b609r101:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lp9d0303b609r102:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 1024))
private noncomputable def lp9d0303b609r103:FQ.R:=.le (.mul (2) (.add (.k 358) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def lp9d0303b609r104:FQ.R:=.le (.v 8) (.k 718)
private noncomputable def lp9d0303b609r105:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp9d0303b609r106:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lp9d0303b609r107:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lp9d0303b609r108:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lp9d0303b609r109:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def lp9d0303b609r110:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lp9d0303b609r111:FQ.R:=.le (.v 8) (.k 853)
private noncomputable def lp9d0303b609r112:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lp9d0303b609r113:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp9d0303b609r114:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 1024))
private noncomputable def lp9d0303b609r115:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp9d0303b609r116:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp9d0303b609r117:FQ.R:=.le (.v 8) (.k 3358)
private noncomputable def lp9d0303b609r118:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def lp9d0303b609r119:FQ.R:=.eq (.v 3) (.k 1024)
private noncomputable def lp9d0303b609r120:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 2))) (.mul (6) (.k 1024))
private noncomputable def lp9d0303b609r121:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 2))) (.v 4)) (.v 0))) (.mul (4) (.v 7))) (.mul (10) (.v 1))) (.mul (48) (.v 8))) (.k 28)) (.v 9)
private noncomputable def lp9d0303b609r122:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp9d0303b609r123:FQ.R:=.le (.v 9) (.k 1310)
private noncomputable def lp9d0303b609r124:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def lp9d0303b609r125:FQ.R:=.le (.v 7) (.k 1379)
private noncomputable def lp9d0303b609r126:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 6)
private noncomputable def lp9d0303b609r127:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lp9d0303b609r128:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def lp9d0303b609r129:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lp9d0303b609r130:FQ.R:=.eq (.v 5) (.k 1024)
private noncomputable def lp9d0303b609r131:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def lp9d0303b609r132:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lp9d0303b609r133:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 341))
private noncomputable def lp9d0303b609r134:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 4)
private noncomputable def lp9d0303b609r135:FQ.R:=.le (.v 9) (.k 1379)
private noncomputable def lp9d0303b609r136:FQ.R:=.le (.v 10) (.k 1295)
private noncomputable def lp9d0303b609r137:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp9d0303b609r138:FQ.R:=.le (.v 10) (.k 1328)
private noncomputable def lp9d0303b609r139:FQ.R:=.le (.v 9) (.k 1364)
private noncomputable def lp9d0303b609r140:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20720176419) (.sub (.v 0) (.v 1))) (.mul (23332066590) (.v 1))) (.mul (-22217298386) (.v 2))) (.mul (3901136795) (.v 3))) (.mul (14630567735) (.sub (.v 4) (.v 5)))) (.mul (-18531688529) (.v 6))) (.mul (-3162248264) (.sub (.v 7) (.v 5)))) (.mul (30000000000) (.v 8))) (.mul (440542318) (.v 9))) (.mul (659534349) (.v 10))) (.mul (100) (.v 11))) (.mul (787805799) (.v 12))) (.mul (790562058) (.v 13))) (.k 0)
private noncomputable def lp9d0303b609r141:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp9d0303b609r142:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp9d0303b609r143:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp9d0303b609r144:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp9d0303b609r145:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp9d0303b609r146:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp9d0303b609r147:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp9d0303b609r148:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp9d0303b609r149:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp9d0303b609r150:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp9d0303b609r151:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp9d0303b609r152:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp9d0303b609r153:FQ.R:=.le (.k 1024) (.v 11)
private noncomputable def lp9d0303b609r154:FQ.R:=.le (.mul (0) (.k 1024)) (.v 13)
private noncomputable def lp9d0303b609r155:FQ.R:=.le (.neg (.k 1024)) (.v 12)
private noncomputable def lp9d0303b609r156:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp9d0303b609r157:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp9d0303b609r158:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp9d0303b609r159:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp9d0303b609r160:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp9d0303b609r161:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def lp9d0303b609r162:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 13)
private noncomputable def lp9d0303b609r163:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 1024))
private noncomputable def lp9d0303b609r164:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lp9d0303b609r165:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp9d0303b609r166:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp9d0303b609r167:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp9d0303b609r168:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def lp9d0303b609r169:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 1024)
private noncomputable def lp9d0303b609r170:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp9d0303b609r171:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 13)
private noncomputable def lp9d0303b609r172:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lp9d0303b609r173:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp9d0303b609r174:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp9d0303b609r175:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp9d0303b609r176:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lp9d0303b609r177:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp9d0303b609r178:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lp9d0303b609r179:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp9d0303b609r180:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def lp9d0303b609r181:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp9d0303b609r182:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp9d0303b609r183:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp9d0303b609r184:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp9d0303b609r185:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp9d0303b609r186:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp9d0303b609r187:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp9d0303b609r188:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp9d0303b609r189:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp9d0303b609r190:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp9d0303b609r191:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp9d0303b609r192:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp9d0303b609r193:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp9d0303b609r194:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp9d0303b609r195:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp9d0303b609r196:FQ.R:=.le (.v 14) (.mul (2) (.v 4))
private noncomputable def lp9d0303b609r197:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp9d0303b609r198:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp9d0303b609r199:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp9d0303b609r200:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp9d0303b609r201:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp9d0303b609r202:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 1024))
private noncomputable def lp9d0303b609r203:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 13)
private noncomputable def lp9d0303b609r204:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9d0303b609r205:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20720176419) (.sub (.v 0) (.v 1))) (.mul (23332066590) (.v 1))) (.mul (-22217298386) (.v 2))) (.mul (3901136795) (.v 3))) (.mul (14630567735) (.sub (.v 4) (.v 5)))) (.mul (-18531688529) (.v 6))) (.mul (-3162248264) (.sub (.v 7) (.v 5)))) (.mul (30000000000) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (440542318) (.v 9))) (.mul (659534349) (.v 10))) (.mul (-7894589548) (.v 11))) (.mul (100) (.v 12))) (.mul (787805799) (.v 13))) (.mul (790562058) (.v 14))) (.k 0)
private noncomputable def lp9d0303b609r206:FQ.R:=.le (.neg (.k 1024)) (.v 13)
private noncomputable def lp9d0303b609r207:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp9d0303b609r208:FQ.R:=.le (.sub (.v 11) (.k 1024)) (.v 8)
private noncomputable def lp9d0303b609r209:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp9d0303b609r210:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp9d0303b609r211:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp9d0303b609r212:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp9d0303b609r213:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 14)
private noncomputable def lp9d0303b609r214:FQ.R:=.le (.mul (2) (.k 1024)) (.v 11)
private noncomputable def lp9d0303b609r215:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp9d0303b609r216:FQ.R:=.eq (.v 11) (.mul (3) (.k 1024))
private noncomputable def lp9d0303b609r217:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp9d0303b609r218:FQ.R:=.le (.mul (4) (.k 1024)) (.v 11)
private noncomputable def lp9d0303b609r219:FQ.R:=.le (.mul (4) (.k 1024)) (.v 8)
private noncomputable def lp9d0303b609r220:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp9d0303b609r221:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp9d0303b609r222:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def lp9d0303b609r223:FQ.R:=.le (.mul (2) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9d0303b609r224:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp9d0303b609r225:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp9d0303b609r226:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp9d0303b609r227:FQ.R:=.eq (.v 11) (.k 1024)
private noncomputable def lp9d0303b609r228:FQ.R:=.le (.mul (4) (.k 1024)) (.v 13)
private noncomputable def lp9d0303b609r229:FQ.R:=.le (.mul (6) (.k 1024)) (.v 14)
private noncomputable def lp9d0303b609r230:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 1024))
private noncomputable def lp9d0303b609r231:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 14)
private noncomputable def lp9d0303b609r232:FQ.R:=.le (.add (.k 1126) (.k 1)) (.v 7)
private noncomputable def lp9d0303b609r233:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp9d0303b609r234:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 1024))
private noncomputable def lp9d0303b609r235:FQ.R:=.le (.mul (0) (.k 1024)) (.v 14)
private noncomputable def lp9d0303b609r236:FQ.R:=.le (.mul (2) (.add (.k 358) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9d0303b609r237:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp9d0303b609r238:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp9d0303b609r239:FQ.R:=.le (.add (.k 718) (.k 1)) (.v 4)
private noncomputable def lp9d0303b609r240:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp9d0303b609r241:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp9d0303b609r242:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp9d0303b609r243:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def lp9d0303b609r244:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp9d0303b609r245:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp9d0303b609r246:FQ.R:=.le (.mul (5) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9d0303b609r247:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9d0303b609r248:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lp9d0303b609r249:FQ.R:=.le (.v 15) (.k 1024)
private noncomputable def lp9d0303b609r250:FQ.R:=.le (.mul (2) (.k 1024)) (.v 13)
private noncomputable def lp9d0303b609r251:FQ.R:=.le (.v 15) (.mul (2) (.k 1024))
private noncomputable def lp9d0303b609r252:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 11)) (.k 1024))
private noncomputable def lp9d0303b609r253:FQ.R:=.le (.sub (.v 15) (.k 1024)) (.v 13)
private noncomputable def lp9d0303b609r254:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (2) (.v 15))) (.v 14)
private noncomputable def lp9d0303b609r255:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lp9d0303b609r256:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp9d0303b609r257:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lp9d0303b609r258:FQ.R:=.le (.v 7) (.k 1126)
private noncomputable def lp9d0303b609r259:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp9d0303b609r260:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 1024))
private noncomputable def lp9d0303b609r261:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def lp9d0303b609r262:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lp9d0303b609r263:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def lp9d0303b609r264:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp9d0303b609r265:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 14)
private noncomputable def lp9d0303b609r266:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 341))
private noncomputable def lp9d0303b609r267:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 342))
private noncomputable def lp9d0303b609r268:FQ.R:=.le (.v 9) (.k 1346)
private noncomputable def lp9d0303b609r269:FQ.R:=.le (.add (.k 1346) (.k 1)) (.v 9)
private noncomputable def lp9d0303b609r270:FQ.R:=.le (.v 3) (.k 853)
private noncomputable def lp9d0303b609r271:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 3)
private noncomputable def lp9d0303b609r272:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 343))
private noncomputable def lp9d0303b609r273:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp9d0303b609r274:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 3)
private noncomputable def lp9d0303b609r275:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp9d0303b609r276:FQ.R:=.le (.add (.k 1310) (.k 1)) (.v 9)
private noncomputable def lp9d0303b609r277:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp9d0303b609r278:FQ.R:=.le (.v 9) (.k 1328)
private noncomputable def lp9d0303b609r279:FQ.R:=.le (.v 10) (.k 1364)
private noncomputable def lp9d0303b609r280:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9d0303b609r281:FQ.R:=.le (.add (.k 1328) (.k 1)) (.v 9)
private noncomputable def lp9d0303b609r282:FQ.R:=.le (.v 10) (.k 1371)
private noncomputable def lp9d0303b609r283:FQ.R:=.le (.add (.k 1371) (.k 1)) (.v 10)
private noncomputable def lp9d0303b609r284:FQ.R:=.le (.add (.k 684) (.k 1)) (.v 4)
private noncomputable def lp9d0303b609r285:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 342))
private noncomputable def lp9d0303b609r286:FQ.R:=.le (.mul (2) (.add (.k 342) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9d0303b609r287:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lp9d0303b609r288:FQ.R:=.le (.add (.k 3358) (.k 1)) (.v 9)
private noncomputable def lp9d0303b609r289:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lp9d0303b609r290:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp9d0303b609r291:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lp9d0303b609r292:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lp9d0303b609r293:FQ.R:=.le (.v 9) (.k 3389)
private noncomputable def lp9d0303b609r294:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def lp9d0303b609r295:FQ.R:=.le (.add (.k 3389) (.k 1)) (.v 9)
private noncomputable def lp9d0303b609r296:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp9d0303b609r297:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp9d0303b609r298:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lp9d0303b609r299:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp9d0303b609r300:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lp9d0303b609r301:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp9d0303b609r302:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp9d0303b609r303:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 855))
private noncomputable def lp9d0303b609r304:FQ.R:=.le (.mul (4) (.add (.k 855) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp9d0303b609r305:FQ.R:=.le (.v 3) (.k 1109)
private noncomputable def lp9d0303b609r306:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 1024))
private noncomputable def lp9d0303b609r307:FQ.R:=.le (.add (.k 1109) (.k 1)) (.v 3)
private noncomputable def lp9d0303b609r308:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp9d0303b609r309:FQ.R:=.le (.mul (8) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9d0303b609r310:FQ.R:=.eq (.v 11) (.mul (2) (.k 1024))
private noncomputable def lp9d0303b609r311:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lp9d0303b609r312:FQ.R:=.le (.v 16) (.k 1024)
private noncomputable def lp9d0303b609r313:FQ.R:=.le (.v 16) (.mul (2) (.k 1024))
private noncomputable def lp9d0303b609r314:FQ.R:=.le (.v 16) (.mul (3) (.k 1024))
private noncomputable def lp9d0303b609r315:FQ.R:=.le (.sub (.v 16) (.k 1024)) (.v 13)
private noncomputable def lp9d0303b609r316:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (2) (.v 16))) (.v 14)
private noncomputable def lp9d0303b609r317:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def lp9d0303b609r318:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def lp9d0303b609r319:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 358))
private noncomputable def lp9d0303b609r320:FQ.R:=.le (.add (.k 716) (.k 1)) (.v 4)
private noncomputable def lp9d0303b609r321:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp9d0303b609r322:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
@[reducible] private noncomputable def lp9d0303b609c0:List FQ.C:=[⟨[lp9d0303b609r0,lp9d0303b609r1],[1,1]⟩,⟨[lp9d0303b609r1,lp9d0303b609r0],[1,1]⟩,⟨[lp9d0303b609r2,lp9d0303b609r3],[1,1]⟩]
private theorem lp9d0303b609k0:FQ.allOk 1 lp9d0303b609c0=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c1:List FQ.C:=[⟨[lp9d0303b609r4,lp9d0303b609r5,lp9d0303b609r6],[4,1,1]⟩,⟨[lp9d0303b609r4,lp9d0303b609r5,lp9d0303b609r7],[4,1,1]⟩,⟨[lp9d0303b609r4,lp9d0303b609r5,lp9d0303b609r8],[4,1,1]⟩,⟨[lp9d0303b609r9,lp9d0303b609r10,lp9d0303b609r11],[2,1,1]⟩,⟨[lp9d0303b609r12,lp9d0303b609r0,lp9d0303b609r13],[1,1,1]⟩]
private theorem lp9d0303b609k1:FQ.allOk 2 lp9d0303b609c1=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c2:List FQ.C:=[⟨[lp9d0303b609r14,lp9d0303b609r15],[1,1]⟩,⟨[lp9d0303b609r16,lp9d0303b609r17],[1,1]⟩,⟨[lp9d0303b609r18,lp9d0303b609r19],[1,1]⟩,⟨[lp9d0303b609r19,lp9d0303b609r18],[1,1]⟩]
private theorem lp9d0303b609k2:FQ.allOk 3 lp9d0303b609c2=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c3:List FQ.C:=[⟨[lp9d0303b609r4,lp9d0303b609r20,lp9d0303b609r21,lp9d0303b609r22,lp9d0303b609r23,lp9d0303b609r24],[8,-4,1,4,4,8]⟩]
private theorem lp9d0303b609k3:FQ.allOk 5 lp9d0303b609c3=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c4:List FQ.C:=[⟨[lp9d0303b609r9,lp9d0303b609r25,lp9d0303b609r26,lp9d0303b609r27,lp9d0303b609r28,lp9d0303b609r29,lp9d0303b609r30],[3,2,3,4,1,1,6]⟩,⟨[lp9d0303b609r31,lp9d0303b609r32,lp9d0303b609r33,lp9d0303b609r27,lp9d0303b609r34,lp9d0303b609r35,lp9d0303b609r36],[5,3,3,4,1,6,3]⟩,⟨[lp9d0303b609r31,lp9d0303b609r32,lp9d0303b609r37,lp9d0303b609r38,lp9d0303b609r39,lp9d0303b609r40],[2,1,1,1,-3,1]⟩]
private theorem lp9d0303b609k4:FQ.allOk 6 lp9d0303b609c4=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c5:List FQ.C:=[⟨[lp9d0303b609r9,lp9d0303b609r41,lp9d0303b609r27,lp9d0303b609r42,lp9d0303b609r43,lp9d0303b609r44,lp9d0303b609r45,lp9d0303b609r46],[3,3,4,3,1,2,3,8]⟩,⟨[lp9d0303b609r9,lp9d0303b609r25,lp9d0303b609r26,lp9d0303b609r27,lp9d0303b609r47,lp9d0303b609r48,lp9d0303b609r49,lp9d0303b609r50],[3,3,5,6,1,-1,1,9]⟩,⟨[lp9d0303b609r31,lp9d0303b609r51,lp9d0303b609r27,lp9d0303b609r52,lp9d0303b609r53,lp9d0303b609r54,lp9d0303b609r55,lp9d0303b609r40],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem lp9d0303b609k5:FQ.allOk 7 lp9d0303b609c5=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c6:List FQ.C:=[⟨[lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r33,lp9d0303b609r56,lp9d0303b609r57,lp9d0303b609r58,lp9d0303b609r59,lp9d0303b609r60,lp9d0303b609r61],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r33,lp9d0303b609r56,lp9d0303b609r57,lp9d0303b609r58,lp9d0303b609r59,lp9d0303b609r62,lp9d0303b609r61],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r33,lp9d0303b609r56,lp9d0303b609r57,lp9d0303b609r58,lp9d0303b609r59,lp9d0303b609r63,lp9d0303b609r61],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp9d0303b609r9,lp9d0303b609r25,lp9d0303b609r26,lp9d0303b609r56,lp9d0303b609r64,lp9d0303b609r65,lp9d0303b609r66,lp9d0303b609r67,lp9d0303b609r68],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp9d0303b609r9,lp9d0303b609r25,lp9d0303b609r26,lp9d0303b609r56,lp9d0303b609r64,lp9d0303b609r65,lp9d0303b609r66,lp9d0303b609r67,lp9d0303b609r69],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp9d0303b609r9,lp9d0303b609r25,lp9d0303b609r26,lp9d0303b609r56,lp9d0303b609r64,lp9d0303b609r65,lp9d0303b609r67,lp9d0303b609r70,lp9d0303b609r71],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lp9d0303b609r72,lp9d0303b609r73,lp9d0303b609r74,lp9d0303b609r75,lp9d0303b609r76,lp9d0303b609r77,lp9d0303b609r78,lp9d0303b609r79,lp9d0303b609r80],[5,5,11,54,-10,27,28,5,210]⟩,⟨[lp9d0303b609r9,lp9d0303b609r25,lp9d0303b609r81,lp9d0303b609r82,lp9d0303b609r83,lp9d0303b609r84,lp9d0303b609r85,lp9d0303b609r86],[12,8,4,4,12,8,-3,12]⟩,⟨[lp9d0303b609r31,lp9d0303b609r87,lp9d0303b609r88,lp9d0303b609r89,lp9d0303b609r90,lp9d0303b609r91,lp9d0303b609r92,lp9d0303b609r93],[14,4,12,8,-3,6,6,12]⟩]
private theorem lp9d0303b609k6:FQ.allOk 8 lp9d0303b609c6=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c7:List FQ.C:=[⟨[lp9d0303b609r31,lp9d0303b609r32,lp9d0303b609r33,lp9d0303b609r56,lp9d0303b609r57,lp9d0303b609r65,lp9d0303b609r94,lp9d0303b609r95,lp9d0303b609r96,lp9d0303b609r97],[10,14,6,2,2,12,-6,1,10,6]⟩,⟨[lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r98,lp9d0303b609r99,lp9d0303b609r100,lp9d0303b609r101,lp9d0303b609r102,lp9d0303b609r103,lp9d0303b609r97,lp9d0303b609r104],[14,2,2,12,6,-6,1,6,6,16]⟩,⟨[lp9d0303b609r9,lp9d0303b609r105,lp9d0303b609r106,lp9d0303b609r107,lp9d0303b609r108,lp9d0303b609r75,lp9d0303b609r109,lp9d0303b609r110,lp9d0303b609r111,lp9d0303b609r112],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[lp9d0303b609r31,lp9d0303b609r32,lp9d0303b609r33,lp9d0303b609r113,lp9d0303b609r84,lp9d0303b609r114,lp9d0303b609r115,lp9d0303b609r116,lp9d0303b609r54,lp9d0303b609r117],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lp9d0303b609k7:FQ.allOk 9 lp9d0303b609c7=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c8:List FQ.C:=[⟨[lp9d0303b609r31,lp9d0303b609r32,lp9d0303b609r118,lp9d0303b609r119,lp9d0303b609r120,lp9d0303b609r121,lp9d0303b609r122,lp9d0303b609r123,lp9d0303b609r124,lp9d0303b609r125,lp9d0303b609r126],[20,40,20,40,15,4,40,4,192,16,220]⟩]
private theorem lp9d0303b609k8:FQ.allOk 10 lp9d0303b609c8=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c9:List FQ.C:=[⟨[lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r127,lp9d0303b609r128,lp9d0303b609r129,lp9d0303b609r130,lp9d0303b609r131,lp9d0303b609r132,lp9d0303b609r133,lp9d0303b609r134,lp9d0303b609r135,lp9d0303b609r136],[21,30,21,55,180,140,-30,3,49,19,12,3]⟩,⟨[lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r127,lp9d0303b609r128,lp9d0303b609r129,lp9d0303b609r137,lp9d0303b609r130,lp9d0303b609r131,lp9d0303b609r132,lp9d0303b609r138,lp9d0303b609r139,lp9d0303b609r111],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
private theorem lp9d0303b609k9:FQ.allOk 11 lp9d0303b609c9=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c10:List FQ.C:=[⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r146,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r149,lp9d0303b609r150,lp9d0303b609r151,lp9d0303b609r152],[1,30000000000,6233736023,2611890171,100,440542318,659534349,4045248133,7423039336,4045264134,7063385059,16001,-3901120794,787805799,790562058]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r146,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r149,lp9d0303b609r150,lp9d0303b609r151,lp9d0303b609r153,lp9d0303b609r154],[1,30000000000,6233736023,2611890171,440542318,659534349,4045248133,7423039336,4045264134,7063385059,16001,-3901120794,787805799,100,790562058]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r143,lp9d0303b609r156,lp9d0303b609r157,lp9d0303b609r158,lp9d0303b609r159,lp9d0303b609r160,lp9d0303b609r149,lp9d0303b609r161,lp9d0303b609r162],[12,360000000000,9453669588,248641925016,31342682052,1200,5286507816,7914412188,39429365140,82361644136,222380262348,2398976572,137619833652,43891703205,9486744696]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r143,lp9d0303b609r156,lp9d0303b609r157,lp9d0303b609r158,lp9d0303b609r159,lp9d0303b609r160,lp9d0303b609r149,lp9d0303b609r161,lp9d0303b609r153,lp9d0303b609r154],[12,360000000000,9453669588,248641925016,31342682052,5286507816,7914412188,39429365140,82361644136,222380262348,2398976572,137619833652,43891703205,1200,9486744696]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r143,lp9d0303b609r156,lp9d0303b609r157,lp9d0303b609r158,lp9d0303b609r159,lp9d0303b609r160,lp9d0303b609r149,lp9d0303b609r163,lp9d0303b609r164],[12,360000000000,9453669588,248641925016,31342682052,1200,5286507816,7914412188,39429365140,82361644136,222380262348,2398976572,137619833652,34404958509,9486744696]⟩]
private theorem lp9d0303b609k10:FQ.allOk 14 lp9d0303b609c10=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c11:List FQ.C:=[⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r167,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r168,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r170,lp9d0303b609r171],[4,120000000000,3151223196,31670288438,113223729791,8633084015,4400306668,10447560684,400,1102634923,700548437,19638967197,81057220252,-12701750131,659534349,3162248232]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r167,lp9d0303b609r32,lp9d0303b609r168,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r170,lp9d0303b609r153,lp9d0303b609r154],[4,120000000000,3151223196,31670288438,113223729791,8633084015,4400306668,10447560684,1102634923,700548437,19638967197,81057220252,-12701750131,659534349,400,3162248232]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r167,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r172,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r173,lp9d0303b609r170,lp9d0303b609r171],[12,360000000000,9453669588,123115387205,383024604817,8414389574,31342682052,1200,18018149506,28564883463,31889677332,269634898908,-42515790085,1102634923,1978603047,9486744696]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r167,lp9d0303b609r32,lp9d0303b609r172,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r173,lp9d0303b609r170,lp9d0303b609r153,lp9d0303b609r154],[12,360000000000,9453669588,123115387205,383024604817,8414389574,31342682052,18018149506,28564883463,31889677332,269634898908,-42515790085,1102634923,1978603047,1200,9486744696]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r174,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r169,lp9d0303b609r173,lp9d0303b609r176,lp9d0303b609r171],[6,180000000000,4726834794,15858295424,8900103216,15671341026,600,82029118974,3957206094,15944838666,48549034824,42377377746,-38473898681,881084636,95245388514,4743372348]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r174,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r169,lp9d0303b609r173,lp9d0303b609r176,lp9d0303b609r153,lp9d0303b609r154],[6,180000000000,4726834794,15858295424,8900103216,15671341026,82029118974,3957206094,15944838666,48549034824,42377377746,-38473898681,881084636,95245388514,600,4743372348]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r178,lp9d0303b609r179,lp9d0303b609r171,lp9d0303b609r180],[4,120000000000,3151223196,11397205468,55746186544,28251708152,10447560684,400,22936638942,81118536404,-12711983155,20298501546,40996,881084636,3162248232,8810928352]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r156,lp9d0303b609r159,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r171,lp9d0303b609r181],[4,120000000000,3151223196,59857024432,64557278880,10629892444,10447560684,400,8810846360,22936638942,8810928352,81118618396,-12711983155,20298501546,3162248232,881084636]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r156,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r171,lp9d0303b609r182,lp9d0303b609r183],[20,600000000000,15756115980,32596182640,88108373660,52237803420,2000,88108873560,17479000790,97204193920,141266881260,-63559915775,4288313810,15811241160,2202732088,2202691092]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r178,lp9d0303b609r171,lp9d0303b609r185],[4,120000000000,3151223196,24613557000,29313893440,8810928352,15035315624,10447560684,400,22936638942,54686079316,-12711983155,20298501546,13216269540,3162248232,881084636]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r171,lp9d0303b609r186],[12,360000000000,9453669588,3353900120,35076602160,26432785056,84754755492,31342682052,1200,17621692720,68809916826,137625698868,-38135949465,60895504638,9486744696,440542318]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r171,lp9d0303b609r187],[12,360000000000,9453669588,20975592840,70319987600,26432785056,84754755492,31342682052,1200,8810846360,68809916826,155247391588,-38135949465,60895504638,9486744696,220271159]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r175,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r179,lp9d0303b609r153,lp9d0303b609r154],[4,120000000000,3151223196,11397287460,64557278880,8810928352,10629892444,10447560684,8810846360,22936638942,81118618396,-12711983155,20298501546,881084636,400,3162248232]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r188,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r189,lp9d0303b609r171,lp9d0303b609r190,lp9d0303b609r180],[20,600000000000,15756115980,115864040385,141258745740,52237803420,2000,114683194710,266227113170,139365158890,-63559915775,101492507730,10249,15811241160,4405412931,44054436780]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r171,lp9d0303b609r181],[4,120000000000,3151223196,51046096080,64557278880,8810928352,10629892444,10447560684,400,8810846360,22936638942,81118618396,-12711983155,20298501546,3162248232,881084636]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r171,lp9d0303b609r191,lp9d0303b609r183],[4,120000000000,3151223196,11692200720,8810928352,28251585164,10447560684,400,8810846360,22936638942,45875232956,-12711983155,20298501546,3162248232,1818982080,881084636]⟩]
private theorem lp9d0303b609k11:FQ.allOk 15 lp9d0303b609c11=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c12:List FQ.C:=[⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r189,lp9d0303b609r171,lp9d0303b609r191,lp9d0303b609r185],[4,120000000000,3151223196,2881354360,81992,37062431524,10447560684,400,22936638942,45875232956,-12711983155,20298501546,440542318,3162248232,4021693670,440542318]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r189,lp9d0303b609r171,lp9d0303b609r191,lp9d0303b609r192,lp9d0303b609r180],[20,600000000000,15756115980,14405541920,229367004360,52237803420,2000,114683194710,229375754820,-63559915775,101492507730,10249,15811241160,9095576585,4405412931,44054436780]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r171,lp9d0303b609r191,lp9d0303b609r182,lp9d0303b609r183],[20,600000000000,15756115980,32362441040,152950126540,52237803420,2000,55746432520,114683194710,205991763340,-63559915775,101492507730,15811241160,32479311840,584610036,3820813144]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r188,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r189,lp9d0303b609r171,lp9d0303b609r191,lp9d0303b609r185],[4,120000000000,3151223196,81992,37062431524,10447560684,400,22936638942,44434555776,1440677180,-12711983155,20298501546,440542318,3162248232,5462370850,440542318]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r188,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r189,lp9d0303b609r171,lp9d0303b609r191,lp9d0303b609r193],[4,120000000000,3151223196,81992,37062431524,10447560684,400,22936638942,44434555776,1440677180,-12711983155,20298501546,440542318,3162248232,5462370850,440542318]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r189,lp9d0303b609r171,lp9d0303b609r191,lp9d0303b609r194,lp9d0303b609r180],[260,7800000000000,204829507740,2811082303300,679091444460,26000,1408301036470,82580494760,2805668295420,-826278905075,1236822105730,4405546168,205546135080,145797324120,8810825862,484599419520]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r189,lp9d0303b609r171,lp9d0303b609r191,lp9d0303b609r195,lp9d0303b609r180],[280,8400000000000,220585623720,201677586880,3034921543800,731329247880,28000,1605564725940,3211260567480,-889838820850,1420895108220,8810969348,221357376240,171392201500,4405412931,440545597680]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r189,lp9d0303b609r171,lp9d0303b609r196,lp9d0303b609r190],[340,10200000000000,267853971660,2467032571640,2844962198920,888042658140,34000,224241678660,2841932177260,3370580398700,1961003481740,-1080518568175,61675988524,268791099720,1982441711080,13216205536]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r197,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r171,lp9d0303b609r196,lp9d0303b609r198,lp9d0303b609r192],[20,600000000000,15756115980,14405541920,132162810440,52237803420,2000,9095320360,114683194710,229375754820,-63559915775,101492507730,15811241160,44054436780,10249,4405412931]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r197,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r189,lp9d0303b609r171,lp9d0303b609r196,lp9d0303b609r193],[40,1200000000000,31512231960,28811083840,330406302395,104475606840,4000,40218217825,229366389420,458751509640,-127119831550,202985015460,4405433429,31622482320,614940,4405412931]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r197,lp9d0303b609r156,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r189,lp9d0303b609r171,lp9d0303b609r196,lp9d0303b609r194],[260,7800000000000,204829507740,1696086140140,679091444460,26000,145797324120,1408301036470,82580494760,2805668295420,-826278905075,1236822105730,4405546168,205546135080,484599419520,8810825862]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r178,lp9d0303b609r171,lp9d0303b609r196,lp9d0303b609r195],[12,360000000000,9453669588,3353654144,8643325152,75943786144,31342682052,1200,68809916826,137625452892,-38135949465,60895504638,8810969348,9486744696,26432785056,220271159]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r174,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r189,lp9d0303b609r153,lp9d0303b609r154],[4,120000000000,3151223196,13216205536,8810764368,24141057256,10447560684,26432539080,2638137396,45873277884,45873277884,10631847516,-12711983155,881084636,400,3162248232]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r197,lp9d0303b609r156,lp9d0303b609r159,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r178,lp9d0303b609r199,lp9d0303b609r171],[4,120000000000,3151223196,29313893440,8810992356,10447560684,400,6224323268,22936638942,8810928352,54686079316,-12711983155,20298501546,13216269540,881084636,3162248232]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r197,lp9d0303b609r156,lp9d0303b609r159,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r178,lp9d0303b609r199,lp9d0303b609r153,lp9d0303b609r154],[4,120000000000,3151223196,29313893440,8810992356,10447560684,6224323268,22936638942,8810928352,54686079316,-12711983155,20298501546,13216269540,881084636,400,3162248232]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r200,lp9d0303b609r171,lp9d0303b609r190,lp9d0303b609r180],[40,1200000000000,31512231960,510459269715,557461250500,282517491480,104475606840,4000,229366389420,811184954080,-127119831550,202985015460,10249,31622482320,8810836111,88109181030]⟩]
private theorem lp9d0303b609k12:FQ.allOk 15 lp9d0303b609c12=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c13:List FQ.C:=[⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r188,lp9d0303b609r169,lp9d0303b609r171,lp9d0303b609r183],[4,120000000000,3151223196,1145845912,10447560684,400,8810846360,2638137396,10629892444,8810928352,28251585164,11777547432,34097685524,-12711983155,3162248232,881084636]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r188,lp9d0303b609r169,lp9d0303b609r200,lp9d0303b609r171,lp9d0303b609r185],[44,1320000000000,34663455156,74280229552,114923167524,4400,29019511356,116928816884,70487672792,310767436804,142769291292,432345042104,-139831814705,2643253908,34784730552,7048677088]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r188,lp9d0303b609r169,lp9d0303b609r171,lp9d0303b609r186],[12,360000000000,9453669588,12248384096,31342682052,1200,17621692720,7914412188,31889677332,26432785056,84754755492,35332642296,102293056572,-38135949465,9486744696,440542318]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r188,lp9d0303b609r169,lp9d0303b609r171,lp9d0303b609r187],[12,360000000000,9453669588,12248384096,31342682052,1200,8810846360,7914412188,31889677332,26432785056,84754755492,35332642296,119914749292,-38135949465,9486744696,220271159]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r200,lp9d0303b609r171,lp9d0303b609r192,lp9d0303b609r180],[40,1200000000000,31512231960,65192877730,440543316755,104475606840,4000,211175492475,18190896945,458751509640,-127119831550,184794118515,10249,31622482320,8810836111,88109181030]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r156,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r188,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r171,lp9d0303b609r181],[4,120000000000,3151223196,27578384992,10447560684,400,8810846360,12306746498,8810928352,10629892444,38210086512,42908531884,-12711983155,9668609102,3162248232,881084636]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r156,lp9d0303b609r159,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r171,lp9d0303b609r182,lp9d0303b609r183],[60,1800000000000,47268347940,584354000,458733508820,156713410260,6000,167122426760,344049584130,97204193920,618209031620,-190679747325,304477523190,47433723480,1747986568,11468282972]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r188,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r200,lp9d0303b609r171,lp9d0303b609r185],[44,1320000000000,34663455156,3792556760,70487672792,310767436804,114923167524,4400,252303028362,453536728096,121577605300,-139831814705,223283517006,2643253908,34784730552,7048677088]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r156,lp9d0303b609r159,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r171,lp9d0303b609r186],[12,360000000000,9453669588,29786685176,35076602160,84754755492,31342682052,1200,17621692720,68809916826,26432785056,137625698868,-38135949465,60895504638,9486744696,440542318]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r200,lp9d0303b609r171,lp9d0303b609r193],[44,1320000000000,34663455156,125370162060,243155210600,70487672792,310767436804,114923167524,4400,252303028362,575114333396,-139831814705,223283517006,2643253908,34784730552,7048677088]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r197,lp9d0303b609r156,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r200,lp9d0303b609r171,lp9d0303b609r194,lp9d0303b609r180],[500,15000000000000,393902899500,5308547646940,1305945085500,50000,165157492760,2694715697310,172364170440,5381960426060,-1588997894375,2364948522810,4405546168,395281029000,17621672222,1057310582320]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r200,lp9d0303b609r171,lp9d0303b609r185],[44,1320000000000,34663455156,125370162060,243155210600,70487672792,310767436804,114923167524,4400,252303028362,575114333396,-139831814705,223283517006,2643253908,34784730552,7048677088]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r197,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r200,lp9d0303b609r171,lp9d0303b609r195,lp9d0303b609r180],[520,15600000000000,409659015480,374544089920,5683008937260,1358182888920,52000,104319118620,2981763062460,5963769625320,-1652557810150,2638805200980,8810969348,411092270160,8810836111,1057310992280]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r156,lp9d0303b609r159,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r171,lp9d0303b609r183],[4,120000000000,3151223196,11692200720,6991946272,28251585164,10447560684,400,8810846360,22936638942,1818982080,45875232956,-12711983155,20298501546,3162248232,881084636]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r174,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r169,lp9d0303b609r173,lp9d0303b609r200,lp9d0303b609r153,lp9d0303b609r154],[300,9000000000000,236341739700,713543614105,1873685988510,783567051300,3625229006130,197860304700,797241933300,2427451741200,2118868887300,-891869891815,12305768962,47622694257,30000,237168617400]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r201,lp9d0303b609r171,lp9d0303b609r190,lp9d0303b609r180],[60,1800000000000,47268347940,765688468990,836191568280,423776647180,156713410260,6000,344049584130,1216777226140,-190679747325,304477523190,20498,47433723480,13216249042,132163925280]⟩]
private theorem lp9d0303b609k13:FQ.allOk 15 lp9d0303b609c13=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c14:List FQ.C:=[⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r188,lp9d0303b609r169,lp9d0303b609r201,lp9d0303b609r171,lp9d0303b609r185],[20,600000000000,15756115980,34364480230,52237803420,2000,13190686980,53149462220,44054641760,141257925820,58887737160,214542659420,-63559915775,1321626954,15811241160,3083796226]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r197,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r201,lp9d0303b609r171,lp9d0303b609r192,lp9d0303b609r180],[60,1800000000000,47268347940,43216625760,660815154490,156713410260,6000,27286473530,344049584130,688127264460,-190679747325,304477523190,20498,47433723480,13216249042,132163925280]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r201,lp9d0303b609r171,lp9d0303b609r185],[20,600000000000,15756115980,63594572070,146569467200,44054641760,141257925820,52237803420,2000,114683194710,273430396580,-63559915775,101492507730,1321626954,15811241160,3083796226]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r201,lp9d0303b609r171,lp9d0303b609r193],[20,600000000000,15756115980,63594572070,146569467200,44054641760,141257925820,52237803420,2000,114683194710,273430396580,-63559915775,101492507730,1321626954,15811241160,3083796226]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r197,lp9d0303b609r156,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r201,lp9d0303b609r171,lp9d0303b609r194,lp9d0303b609r180],[380,11400000000000,299366203620,4075027236420,992518264980,38000,155477408440,2051508366890,127472332600,4093814360740,-1207638399725,1800885314270,4405546168,300413582040,13216249042,837038193440]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r197,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r169,lp9d0303b609r177,lp9d0303b609r201,lp9d0303b609r171,lp9d0303b609r195,lp9d0303b609r180],[400,12000000000000,315122319600,288110838400,4449488526740,1044756068400,40000,137855660060,2293663894200,4587515096400,-1271198315500,2029850154600,8810969348,316224823200,6608124521,881092835200]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r174,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r169,lp9d0303b609r173,lp9d0303b609r201,lp9d0303b609r153,lp9d0303b609r154],[240,7200000000000,189073391760,554960659865,1308458013780,626853641040,3281164758960,158288243760,637793546640,1941961392960,1695095109840,-745244376290,3494922602,47622694257,24000,189734893920]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r167,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r168,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r202,lp9d0303b609r170,lp9d0303b609r203],[4,120000000000,3151223196,31670288438,113223729791,8633084015,4400306668,10447560684,400,1102634923,700548437,19638967197,81057220252,-12701750131,659534349,3162248232]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r167,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r172,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r202,lp9d0303b609r173,lp9d0303b609r170,lp9d0303b609r203],[12,360000000000,9453669588,123115387205,383024604817,8414389574,31342682052,1200,18018149506,28564883463,31889677332,269634898908,-42515790085,1102634923,1978603047,9486744696]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r174,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r202,lp9d0303b609r173,lp9d0303b609r176,lp9d0303b609r203],[6,180000000000,4726834794,15858295424,8900103216,15671341026,600,82029118974,3957206094,15944838666,48549034824,42377377746,-38473898681,881084636,95245388514,4743372348]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r202,lp9d0303b609r177,lp9d0303b609r179,lp9d0303b609r203],[4,120000000000,3151223196,11397287460,64557278880,8810928352,10629892444,10447560684,400,8810846360,22936638942,81118618396,-12711983155,20298501546,881084636,3162248232]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r174,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r202,lp9d0303b609r189,lp9d0303b609r203],[4,120000000000,3151223196,13216205536,8810764368,24141057256,10447560684,400,26432539080,2638137396,45873277884,45873277884,10631847516,-12711983155,881084636,3162248232]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r202,lp9d0303b609r177,lp9d0303b609r178,lp9d0303b609r199,lp9d0303b609r203],[4,120000000000,3151223196,41762539976,8810992356,10447560684,400,16712315674,8810928352,6224323268,54686079316,-12711983155,14074178278,13216269540,881084636,3162248232]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r174,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r202,lp9d0303b609r173,lp9d0303b609r200,lp9d0303b609r203],[300,9000000000000,236341739700,713543614105,1873685988510,783567051300,30000,3625229006130,197860304700,797241933300,2427451741200,2118868887300,-891869891815,12305768962,47622694257,237168617400]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r174,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r202,lp9d0303b609r173,lp9d0303b609r201,lp9d0303b609r203],[240,7200000000000,189073391760,554960659865,1308458013780,626853641040,24000,3281164758960,158288243760,637793546640,1941961392960,1695095109840,-745244376290,3494922602,47622694257,189734893920]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r167,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r168,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r204,lp9d0303b609r170,lp9d0303b609r203],[4,120000000000,3151223196,31670288438,113223729791,8633084015,4400306668,10447560684,400,1102634923,700548437,19638967197,81057220252,12701750131,659534349,3162248232]⟩]
private theorem lp9d0303b609k14:FQ.allOk 15 lp9d0303b609c14=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c15:List FQ.C:=[⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r172,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r204,lp9d0303b609r173,lp9d0303b609r170,lp9d0303b609r203],[12,360000000000,9453669588,110493802844,366195825669,12621584361,31342682052,1200,26432539080,28564883463,19268092971,269634898908,42515790085,1102634923,1978603047,9486744696]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r174,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r204,lp9d0303b609r173,lp9d0303b609r176,lp9d0303b609r203],[6,180000000000,4726834794,15858295424,8900103216,15671341026,600,82029118974,3957206094,15944838666,48549034824,42377377746,38473898681,881084636,95245388514,4743372348]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r184,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r156,lp9d0303b609r148,lp9d0303b609r204,lp9d0303b609r177,lp9d0303b609r179,lp9d0303b609r203],[4,120000000000,3151223196,11397287460,64557278880,8810928352,10629892444,10447560684,400,8810846360,22936638942,81118618396,12711983155,20298501546,881084636,3162248232]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r174,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r204,lp9d0303b609r189,lp9d0303b609r203],[4,120000000000,3151223196,13216205536,8810764368,24141057256,10447560684,400,26432539080,2638137396,45873277884,45873277884,10631847516,12711983155,881084636,3162248232]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r26,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r156,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r148,lp9d0303b609r204,lp9d0303b609r177,lp9d0303b609r178,lp9d0303b609r199,lp9d0303b609r203],[4,120000000000,3151223196,41762539976,8810992356,10447560684,400,16712315674,8810928352,6224323268,54686079316,12711983155,14074178278,13216269540,881084636,3162248232]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r174,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r204,lp9d0303b609r173,lp9d0303b609r200,lp9d0303b609r203],[300,9000000000000,236341739700,713543614105,1873685988510,783567051300,30000,3625229006130,197860304700,797241933300,2427451741200,2118868887300,891869891815,12305768962,47622694257,237168617400]⟩,⟨[lp9d0303b609r140,lp9d0303b609r141,lp9d0303b609r155,lp9d0303b609r174,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r142,lp9d0303b609r175,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r159,lp9d0303b609r147,lp9d0303b609r204,lp9d0303b609r173,lp9d0303b609r201,lp9d0303b609r203],[240,7200000000000,189073391760,554960659865,1308458013780,626853641040,24000,3281164758960,158288243760,637793546640,1941961392960,1695095109840,745244376290,3494922602,47622694257,189734893920]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r9,lp9d0303b609r184,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r157,lp9d0303b609r158,lp9d0303b609r208,lp9d0303b609r153,lp9d0303b609r209,lp9d0303b609r210,lp9d0303b609r211],[1,787805799,20000835607,6344047279,2611890203,32,100,440542318,659534349,4404934508,7063384963,30000000000,45042049458,11468316471,11468319503,790562058]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r212,lp9d0303b609r156,lp9d0303b609r157,lp9d0303b609r208,lp9d0303b609r153,lp9d0303b609r209,lp9d0303b609r169,lp9d0303b609r210,lp9d0303b609r213],[12,9453669588,135627920084,59596222288,28253540236,1200,5286507816,105817387240,7914412188,15973622036,360000000000,597011673200,137619797652,2423359733,165873373888,9486744696]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r212,lp9d0303b609r156,lp9d0303b609r157,lp9d0303b609r209,lp9d0303b609r169,lp9d0303b609r210,lp9d0303b609r214,lp9d0303b609r215,lp9d0303b609r213],[12,9453669588,135627920084,59596222288,28253540236,1200,5286507816,105817387240,7914412188,15973622036,137619797652,2423359733,165873373888,597011673200,-360000000000,9486744696]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r212,lp9d0303b609r156,lp9d0303b609r157,lp9d0303b609r209,lp9d0303b609r169,lp9d0303b609r210,lp9d0303b609r216,lp9d0303b609r217,lp9d0303b609r213],[12,9453669588,135627920084,59596222288,28253540236,1200,5286507816,105817387240,7914412188,15973622036,137619797652,2423359733,165873373888,-477011673200,120000000000,9486744696]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r212,lp9d0303b609r156,lp9d0303b609r157,lp9d0303b609r209,lp9d0303b609r169,lp9d0303b609r210,lp9d0303b609r218,lp9d0303b609r219,lp9d0303b609r213],[12,9453669588,135627920084,59596222288,28253540236,1200,5286507816,105817387240,7914412188,15973622036,137619797652,2423359733,165873373888,237011673200,360000000000,9486744696]⟩,⟨[lp9d0303b609r205,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r212,lp9d0303b609r156,lp9d0303b609r208,lp9d0303b609r153,lp9d0303b609r209,lp9d0303b609r220,lp9d0303b609r221,lp9d0303b609r222,lp9d0303b609r223,lp9d0303b609r152,lp9d0303b609r213],[8,230485637496,35021891486,800,3524338544,81194006184,5276274792,240000000000,267358604772,121231306616,14126770118,90515321156,15358004730,738888531,6302446392,6324496464]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r158,lp9d0303b609r224,lp9d0303b609r209,lp9d0303b609r225,lp9d0303b609r226,lp9d0303b609r227,lp9d0303b609r228,lp9d0303b609r229],[3,90000000000,32834912637,31189636842,7835670513,300,1321626954,1978603047,11703410385,11350774014,1570036776,3162248264,26216432663,23683768644,2363417397,2371686174]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r209,lp9d0303b609r227,lp9d0303b609r230,lp9d0303b609r231,lp9d0303b609r232,lp9d0303b609r233],[4,120000000000,3151223196,17563744380,87693964200,47510969744,37063409060,400,1762169272,2638137396,28309521504,31578358192,14630567735,3162248232,82936686944,45873277884]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r209,lp9d0303b609r227,lp9d0303b609r234,lp9d0303b609r235,lp9d0303b609r236,lp9d0303b609r233],[12,360000000000,9453669588,149899751852,317474916008,59596222288,28253540236,1200,5286507816,7914412188,153593419688,94735074576,2423359733,9486744696,165873373888,137619833652]⟩]
private theorem lp9d0303b609k15:FQ.allOk 15 lp9d0303b609c15=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c16:List FQ.C:=[⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r157,lp9d0303b609r227,lp9d0303b609r234,lp9d0303b609r235,lp9d0303b609r237,lp9d0303b609r238,lp9d0303b609r239],[12,360000000000,9453669588,137619797652,163881496320,59596222288,28253540236,1200,5286507816,153593419688,94735074576,2423359733,9486744696,15973586036,7914412188,165873373888]⟩]
private theorem lp9d0303b609k16:FQ.allOk 15 lp9d0303b609c16=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c17:List FQ.C:=[⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r156,lp9d0303b609r241,lp9d0303b609r208,lp9d0303b609r153,lp9d0303b609r242,lp9d0303b609r243,lp9d0303b609r211],[20,15756115980,229366329420,107262453312,32837137524,98211702068,154618161776,102380358356,2000,8810846360,13190686980,67661671820,600000000000,773854956816,15873254043,165873373888,15811241160]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r241,lp9d0303b609r208,lp9d0303b609r153,lp9d0303b609r169,lp9d0303b609r243,lp9d0303b609r213],[20,15756115980,229366329420,107262453312,41630928844,89417910748,154618161776,102380358356,2000,8810846360,13190686980,76455463140,600000000000,773854956816,31684495203,165873373888,15811241160]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r241,lp9d0303b609r169,lp9d0303b609r243,lp9d0303b609r214,lp9d0303b609r215,lp9d0303b609r213],[20,15756115980,229366329420,107262453312,41630928844,89417910748,154618161776,102380358356,2000,8810846360,13190686980,76455463140,31684495203,165873373888,773854956816,-600000000000,15811241160]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r241,lp9d0303b609r169,lp9d0303b609r243,lp9d0303b609r216,lp9d0303b609r217,lp9d0303b609r213],[20,15756115980,229366329420,107262453312,41630928844,89417910748,154618161776,102380358356,2000,8810846360,13190686980,76455463140,31684495203,165873373888,-573854956816,200000000000,15811241160]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r241,lp9d0303b609r169,lp9d0303b609r243,lp9d0303b609r218,lp9d0303b609r219,lp9d0303b609r213],[20,15756115980,229366329420,107262453312,41630928844,89417910748,154618161776,102380358356,2000,8810846360,13190686980,76455463140,31684495203,165873373888,173854956816,600000000000,15811241160]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r212,lp9d0303b609r156,lp9d0303b609r157,lp9d0303b609r241,lp9d0303b609r208,lp9d0303b609r153,lp9d0303b609r209,lp9d0303b609r222,lp9d0303b609r245,lp9d0303b609r204,lp9d0303b609r213],[4,3151223196,114713494196,10447560684,400,1762169272,34663506956,2638137396,646988320,1762169272,120000000000,88421641808,86460035952,38824600796,49399571500,7425475339,3162248232]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r212,lp9d0303b609r156,lp9d0303b609r157,lp9d0303b609r241,lp9d0303b609r208,lp9d0303b609r153,lp9d0303b609r209,lp9d0303b609r222,lp9d0303b609r245,lp9d0303b609r246,lp9d0303b609r213],[4,3151223196,114713494196,10447560684,400,1762169272,34663506956,2638137396,646988320,1762169272,120000000000,88421641808,86460035952,38824600796,49399571500,7425475339,3162248232]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r212,lp9d0303b609r156,lp9d0303b609r157,lp9d0303b609r241,lp9d0303b609r208,lp9d0303b609r153,lp9d0303b609r209,lp9d0303b609r222,lp9d0303b609r245,lp9d0303b609r247,lp9d0303b609r213],[4,3151223196,114713494196,10447560684,400,1762169272,34663506956,2638137396,646988320,1762169272,120000000000,88421641808,86460035952,38824600796,49399571500,7425475339,3162248232]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r156,lp9d0303b609r157,lp9d0303b609r153,lp9d0303b609r209,lp9d0303b609r225,lp9d0303b609r152,lp9d0303b609r248,lp9d0303b609r249,lp9d0303b609r231],[6,180000000000,52908693620,14905266422,27374751411,11703410385,600,2643253908,3957206094,60895504638,118505836600,15901205206,2423359733,4726834794,41468343472,41468343472,4743372348]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r156,lp9d0303b609r157,lp9d0303b609r153,lp9d0303b609r209,lp9d0303b609r225,lp9d0303b609r250,lp9d0303b609r248,lp9d0303b609r251,lp9d0303b609r235],[6,180000000000,52908693620,14905266422,27374751411,11703410385,600,2643253908,3957206094,60895504638,118505836600,15901205206,2423359733,4726834794,41468343472,41468343472,4743372348]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r156,lp9d0303b609r157,lp9d0303b609r209,lp9d0303b609r225,lp9d0303b609r227,lp9d0303b609r250,lp9d0303b609r248,lp9d0303b609r252,lp9d0303b609r235],[6,180000000000,52908693620,14905266422,27374751411,11703410385,600,2643253908,3957206094,60895504638,15901205206,2423359733,47367537288,4726834794,41468343472,41468343472,4743372348]⟩,⟨[lp9d0303b609r205,lp9d0303b609r9,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r158,lp9d0303b609r224,lp9d0303b609r208,lp9d0303b609r209,lp9d0303b609r225,lp9d0303b609r226,lp9d0303b609r253,lp9d0303b609r214,lp9d0303b609r254,lp9d0303b609r248],[6,99621939978,4407753657,15671341026,600,2643253908,3957206094,23406820770,22701548028,180000000000,68809898826,6324496528,19597952689,4726834794,189486780672,4743372348,14213579490]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r241,lp9d0303b609r153,lp9d0303b609r209,lp9d0303b609r255,lp9d0303b609r256,lp9d0303b609r257,lp9d0303b609r202,lp9d0303b609r152,lp9d0303b609r213],[4,120000000000,173071668622,82470092778,13813448946,400,1762169272,2638137396,15291092628,57212910212,74977807458,29104541574,56104797122,-44395634202,17557858465,3151223196,3162248232]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r9,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r241,lp9d0303b609r153,lp9d0303b609r209,lp9d0303b609r257,lp9d0303b609r230,lp9d0303b609r231,lp9d0303b609r258],[4,120000000000,3151223196,128753971560,31130890460,10447560684,400,1762169272,2638137396,83114505096,42995927660,116675278048,45873265884,-74126818120,-3901136795,3162248232,102380358356]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r212,lp9d0303b609r157,lp9d0303b609r153,lp9d0303b609r257,lp9d0303b609r230,lp9d0303b609r231,lp9d0303b609r238,lp9d0303b609r259],[20,600000000000,15756115980,229366329420,107262453312,154618161776,102380358356,2000,8810846360,194541855124,34824534296,173854956816,-165873373888,31684495203,15811241160,13190686980,165873373888]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r241,lp9d0303b609r153,lp9d0303b609r255,lp9d0303b609r257,lp9d0303b609r260,lp9d0303b609r152,lp9d0303b609r261],[20,600000000000,318784240168,17844542564,41630928844,244036072524,12962447608,2000,8810846360,13190686980,76455463140,173854956816,89417910748,-165873373888,31684495203,15756115980,15811241160]⟩]
private theorem lp9d0303b609k17:FQ.allOk 16 lp9d0303b609c17=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c18:List FQ.C:=[⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r262,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r265,lp9d0303b609r266,lp9d0303b609r134,lp9d0303b609r80,lp9d0303b609r233,lp9d0303b609r267,lp9d0303b609r268],[28,840000000000,73132924788,2800,1067422960284,3475404708052,2902166082312,-573579611965,22058562372,54627165440,22135737624,1661671648672,1436512939460,622084354808,174924690764,200041699988,42291980536]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r262,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r265,lp9d0303b609r266,lp9d0303b609r134,lp9d0303b609r80,lp9d0303b609r233,lp9d0303b609r269,lp9d0303b609r270],[16,480000000000,41790242736,1600,152717805904,471344104692,458130418536,-91996346137,12604892784,2638137396,12648992928,349401556420,506513293996,355476774176,157111737576,4410539692,200041699988]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r9,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r227,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r263,lp9d0303b609r265,lp9d0303b609r266,lp9d0303b609r134,lp9d0303b609r80,lp9d0303b609r233,lp9d0303b609r267,lp9d0303b609r271],[1,30000000000,41866207683,2202711590,2611890171,100,7894589548,787805799,440542318,2993273656,790562058,13671028061,16328501172,22217298386,9268166137,1102634923,33495924139]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r262,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r265,lp9d0303b609r266,lp9d0303b609r272,lp9d0303b609r134,lp9d0303b609r80,lp9d0303b609r233,lp9d0303b609r270],[4,120000000000,10447560684,400,55821610244,176275677092,160843271400,-32095824649,3151223196,1762169272,3162248232,110505722488,4410539692,138757307652,88869193544,37072664548,42291980536]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r9,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r227,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r263,lp9d0303b609r265,lp9d0303b609r266,lp9d0303b609r272,lp9d0303b609r134,lp9d0303b609r80,lp9d0303b609r233,lp9d0303b609r271],[1,30000000000,41866207683,2202711590,2611890171,100,7894589548,787805799,440542318,2993273656,790562058,13671028061,1102634923,16328501172,22217298386,9268166137,33495924139]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r209,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r265,lp9d0303b609r134,lp9d0303b609r80,lp9d0303b609r233,lp9d0303b609r273,lp9d0303b609r274],[4,120000000000,10447560684,400,1102634923,50273572552,4400306668,40378971528,6462478265,3151223196,659534349,3162248232,37072664548,38595620992,39277934394,130630244367,76656913584]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r262,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r265,lp9d0303b609r266,lp9d0303b609r275,lp9d0303b609r134,lp9d0303b609r80,lp9d0303b609r233,lp9d0303b609r1],[4,120000000000,10447560684,400,1762169272,15879134076,49399571500,66860964888,-7425475339,3151223196,3162248232,63514569232,2638137396,105863508572,88869193544,40597003092,19383943984]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r209,lp9d0303b609r262,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r265,lp9d0303b609r275,lp9d0303b609r134,lp9d0303b609r80,lp9d0303b609r233,lp9d0303b609r276,lp9d0303b609r273],[12,360000000000,31342682052,1200,165873337888,28253540236,84760620708,151242155048,-11703410385,9453669588,9486744696,7914412188,137619833652,100734242744,121791009276,5286507816,329754834208]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r209,lp9d0303b609r257,lp9d0303b609r277,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r265,lp9d0303b609r233,lp9d0303b609r278,lp9d0303b609r279,lp9d0303b609r271],[35,1050000000000,91416155985,3500,84124329734,777605443510,235799345999,70207510513,1028739368230,116759793668,27573202965,30335003253,27669672030,98041148955,99040351857,98256310797,2489973730489]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r209,lp9d0303b609r257,lp9d0303b609r277,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r265,lp9d0303b609r280,lp9d0303b609r233,lp9d0303b609r270],[32,960000000000,2000251255428,83580485472,3200,8821079384,2711204803780,35202453344,670811635660,3006278314864,-786814718455,25209785568,5276274792,25297985856,967392952044,314223475152,2740802869628]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r174,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r209,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r265,lp9d0303b609r280,lp9d0303b609r233,lp9d0303b609r278,lp9d0303b609r271],[496,14880000000000,865750060492,1295497524816,49600,813630191888,11019779999456,1222541488268,6360799392344,1309024900937,390751676304,81782259276,392118780768,3243203481080,4870463864856,676903461436,16951395360212]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r209,lp9d0303b609r257,lp9d0303b609r277,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r265,lp9d0303b609r280,lp9d0303b609r233,lp9d0303b609r281,lp9d0303b609r270],[32,960000000000,2432484145244,83580485472,3200,3143437693596,26381373960,811948905804,3553185236672,-969852115673,25209785568,5276274792,25297985856,1126172380956,314223475152,8821079384,3543521093572]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r265,lp9d0303b609r280,lp9d0303b609r233,lp9d0303b609r271,lp9d0303b609r80,lp9d0303b609r282],[2,60000000000,41467848704,83732415366,5223780342,200,4405423180,24600025456,4885191517,1575611598,881084636,1581124116,14125792582,14125792582,62586425098,44434596772,2205269846]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r265,lp9d0303b609r280,lp9d0303b609r233,lp9d0303b609r271,lp9d0303b609r80,lp9d0303b609r283],[2,60000000000,44992187248,14126729122,5223780342,200,881084636,881084636,17551348368,2241937609,1575611598,1581124116,21174469670,22936638942,23818701114,44434596772,1319068698]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r212,lp9d0303b609r209,lp9d0303b609r257,lp9d0303b609r277,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r265,lp9d0303b609r270,lp9d0303b609r284],[16,480000000000,193964834344,41790242736,1600,4410539692,157111737576,549441608520,17601226672,174173659156,858210522736,-191867160885,12604892784,2638137396,12648992928,564240641444,322464317348]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r157,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r265,lp9d0303b609r237,lp9d0303b609r271,lp9d0303b609r284,lp9d0303b609r285],[4,120000000000,80356671815,10447560684,400,1102634923,88869193544,4400306668,40378971528,6462478265,3151223196,659534349,3162248232,49591259150,76656913584,87346237100,50273572552]⟩]
private theorem lp9d0303b609k18:FQ.allOk 16 lp9d0303b609c18=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c19:List FQ.C:=[⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r157,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r265,lp9d0303b609r237,lp9d0303b609r271,lp9d0303b609r286],[4,120000000000,87346237100,80356671815,10447560684,400,1102634923,88869193544,4400306668,40378971528,6462478265,3151223196,659534349,3162248232,49591259150,76656913584,37072664548]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r177,lp9d0303b609r287,lp9d0303b609r265,lp9d0303b609r266,lp9d0303b609r134,lp9d0303b609r80,lp9d0303b609r288,lp9d0303b609r270],[4,120000000000,10447560684,400,22936638942,41440352838,114459063868,-17557928155,3151223196,20298501546,41440352838,3162248232,128753971560,216067602282,47428840706,1762169272,54627165440]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r9,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r227,lp9d0303b609r152,lp9d0303b609r177,lp9d0303b609r289,lp9d0303b609r263,lp9d0303b609r265,lp9d0303b609r266,lp9d0303b609r134,lp9d0303b609r80,lp9d0303b609r271],[2,60000000000,22937575482,4405423180,5223780342,200,11468319471,15789179096,1575611598,10149250773,440542318,1581124132,1581124116,22936632942,28251579164,44434596772,31748462838]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r177,lp9d0303b609r289,lp9d0303b609r265,lp9d0303b609r280,lp9d0303b609r80,lp9d0303b609r290],[4,120000000000,183497009680,45875150964,10447560684,400,22936638942,63496925676,158572209544,-12711983155,3151223196,20298501546,881084636,3162248232,137623743796,88869193544,54686079316]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r209,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r177,lp9d0303b609r291,lp9d0303b609r265,lp9d0303b609r280,lp9d0303b609r80,lp9d0303b609r292,lp9d0303b609r293],[124,3720000000000,323874381204,12400,711035807202,1097870362368,2620770491708,6220470087368,-994071487865,97687919076,629253547926,1747634244488,98029695192,1423433364452,1657074637496,87313624722,120000002012]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r177,lp9d0303b609r291,lp9d0303b609r265,lp9d0303b609r80,lp9d0303b609r294,lp9d0303b609r295],[12,360000000000,35239439296,248642117028,31342682052,1200,68809916826,-17619737648,59495599280,-11703410385,9453669588,60895504638,102380358356,9486744696,266607580632,120000096004,5286507816]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r177,lp9d0303b609r291,lp9d0303b609r265,lp9d0303b609r280,lp9d0303b609r80,lp9d0303b609r296,lp9d0303b609r297],[12,360000000000,285875154988,31342682052,1200,68809916826,108461658054,311658390684,-38135949465,9453669588,60895504638,156153970022,9486744696,166783874466,340732431680,21259772888,2643253908]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r144,lp9d0303b609r209,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r289,lp9d0303b609r265,lp9d0303b609r280,lp9d0303b609r55,lp9d0303b609r298,lp9d0303b609r233],[4,120000000000,229372160644,10447560684,400,2638137396,183497009680,63496925676,158572209544,-12711983155,3151223196,881084636,3162248232,137623743796,-94627816136,54686079316,45873277884]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r9,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r153,lp9d0303b609r257,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r177,lp9d0303b609r296,lp9d0303b609r299,lp9d0303b609r265,lp9d0303b609r80,lp9d0303b609r271],[16,480000000000,366993667392,10629904444,41790242736,1600,91746555768,7952668776,-67133050772,52368888691,12604892784,81194006184,21259760888,3524338544,12648992928,447223305944,412867285244]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r209,lp9d0303b609r262,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r177,lp9d0303b609r300,lp9d0303b609r301,lp9d0303b609r265],[4,120000000000,69369425876,46931676016,10447560684,400,22936638942,135800869560,60558673508,162235281720,113814227600,-21522829515,3151223196,20298501546,28251585164,1762169272,3162248232]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r241,lp9d0303b609r209,lp9d0303b609r262,lp9d0303b609r257,lp9d0303b609r302,lp9d0303b609r227,lp9d0303b609r247,lp9d0303b609r264,lp9d0303b609r213,lp9d0303b609r266,lp9d0303b609r303],[84,2520000000000,66175687116,886648142556,219398774364,8400,259508651836,258025203136,1145868948715,2476477825313,337179802363,1032625377798,451979419815,37005554712,66407212872,2036210102703,92621333532]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r241,lp9d0303b609r209,lp9d0303b609r262,lp9d0303b609r257,lp9d0303b609r302,lp9d0303b609r227,lp9d0303b609r247,lp9d0303b609r213,lp9d0303b609r266,lp9d0303b609r304],[28,840000000000,22058562372,108759438020,73132924788,2800,12335184904,94726340548,339173386456,163300479071,298750843549,47046156951,165348278158,51978327373,22135737624,157575138707,18466961772]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r209,lp9d0303b609r262,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r247,lp9d0303b609r264,lp9d0303b609r213,lp9d0303b609r280,lp9d0303b609r233],[4,120000000000,3151223196,24029348084,92568951775,10447560684,400,1102634923,88869193544,25552304528,81057220252,91483580584,12701750131,659534349,3162248232,37072664548,39277934394]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r212,lp9d0303b609r209,lp9d0303b609r257,lp9d0303b609r277,lp9d0303b609r227,lp9d0303b609r247,lp9d0303b609r264,lp9d0303b609r213,lp9d0303b609r280,lp9d0303b609r305],[32,960000000000,25209785568,2000251255428,83580485472,3200,8821079384,314223475152,2711204803780,35202453344,670811635660,3006278314864,786814718455,5276274792,25297985856,967392952044,2740802869628]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r157,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r306,lp9d0303b609r264,lp9d0303b609r213,lp9d0303b609r237,lp9d0303b609r259,lp9d0303b609r307],[8,240000000000,6302446392,100547145104,160713343630,20895121368,800,2205269846,177738387088,-28272051212,6612613960,22193122667,1319068698,6324496464,99182518300,37072664548,190386491716]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r26,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r209,lp9d0303b609r257,lp9d0303b609r302,lp9d0303b609r227,lp9d0303b609r247,lp9d0303b609r177,lp9d0303b609r289,lp9d0303b609r213,lp9d0303b609r266],[4,120000000000,3151223196,151970856297,2656960845,10447560684,400,22936638942,11467889197,6153885515,57343040161,43886129222,12711983155,20298501546,881084636,3162248232,34405376687]⟩]
private theorem lp9d0303b609k19:FQ.allOk 16 lp9d0303b609c19=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c20:List FQ.C:=[⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r209,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r247,lp9d0303b609r177,lp9d0303b609r291,lp9d0303b609r287,lp9d0303b609r289,lp9d0303b609r213,lp9d0303b609r280],[4,120000000000,3151223196,123686087636,10447560684,400,22936638942,85183107920,36153886018,103886130228,12711983155,20298501546,23656954034,3686085624,881084636,3162248232,55594624822]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r9,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r262,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r247,lp9d0303b609r177,lp9d0303b609r308,lp9d0303b609r299,lp9d0303b609r213,lp9d0303b609r80],[36,1080000000000,28361008764,127135233454,47834515998,94028046156,3600,206429750478,285733232934,730067565564,601407423120,114407848395,182686513914,127134052310,7929761724,28460234088,1085552028686]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r209,lp9d0303b609r262,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r247,lp9d0303b609r177,lp9d0303b609r300,lp9d0303b609r301,lp9d0303b609r213],[4,120000000000,3151223196,69369425876,46931676016,10447560684,400,22936638942,135800869560,60558673508,162235281720,113814227600,21522829515,20298501546,28251585164,1762169272,3162248232]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r241,lp9d0303b609r209,lp9d0303b609r262,lp9d0303b609r257,lp9d0303b609r302,lp9d0303b609r227,lp9d0303b609r309,lp9d0303b609r264,lp9d0303b609r213],[12,360000000000,9453669588,133001754272,68502487113,31342682052,1200,3307904769,39277934394,96681146814,78862183430,210509535900,32662124856,200305412656,38105250393,1978603047,9486744696]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r257,lp9d0303b609r302,lp9d0303b609r227,lp9d0303b609r309,lp9d0303b609r177,lp9d0303b609r291,lp9d0303b609r289,lp9d0303b609r213],[12,360000000000,9453669588,111185303500,26436203248,178149417944,31342682052,1200,68809916826,52867033232,111189249644,200469141040,38135949465,60895504638,26434494152,2643253908,9486744696]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r209,lp9d0303b609r262,lp9d0303b609r302,lp9d0303b609r277,lp9d0303b609r227,lp9d0303b609r309,lp9d0303b609r177,lp9d0303b609r308,lp9d0303b609r299,lp9d0303b609r213],[12,360000000000,9453669588,69693249567,31342682052,1200,68809916826,65999676581,8810846360,67134040308,35244362976,200469141040,38135949465,60895504638,15063179021,2643253908,9486744696]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r156,lp9d0303b609r209,lp9d0303b609r262,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r309,lp9d0303b609r177,lp9d0303b609r300,lp9d0303b609r301,lp9d0303b609r213],[4,120000000000,3151223196,69369425876,46931676016,10447560684,400,22936638942,135800869560,60558673508,162235281720,113814227600,21522829515,20298501546,28251585164,1762169272,3162248232]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r241,lp9d0303b609r255,lp9d0303b609r257,lp9d0303b609r302,lp9d0303b609r310,lp9d0303b609r215,lp9d0303b609r261],[2,1575611598,23429225296,18682851698,21061490326,9617509491,3408544441,200,881084636,1319068698,7645546314,492592354,-8138138668,10561498401,-60487098240,-60000000000,1581124116]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r241,lp9d0303b609r255,lp9d0303b609r257,lp9d0303b609r302,lp9d0303b609r216,lp9d0303b609r217,lp9d0303b609r261],[2,1575611598,23429225296,18682851698,21061490326,9617509491,3408544441,200,881084636,1319068698,7645546314,492592354,-8138138668,10561498401,-40487098240,20000000000,1581124116]⟩,⟨[lp9d0303b609r205,lp9d0303b609r206,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r241,lp9d0303b609r257,lp9d0303b609r302,lp9d0303b609r218,lp9d0303b609r219,lp9d0303b609r261],[2,1575611598,22936632942,19175444052,21061490326,492592354,9124917137,3901136795,200,881084636,1319068698,7645546314,-8138138668,10561498401,487098240,60000000000,1581124116]⟩]
private theorem lp9d0303b609k20:FQ.allOk 16 lp9d0303b609c20=true:=by decide +kernel
@[reducible] private noncomputable def lp9d0303b609c21:List FQ.C:=[⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r241,lp9d0303b609r153,lp9d0303b609r225,lp9d0303b609r152,lp9d0303b609r311,lp9d0303b609r312,lp9d0303b609r231],[10,300000000000,114683164710,53631226656,20815464422,44708955374,45624585685,19505683975,1000,4405423180,6595343490,38227731570,86927478408,31684495203,7878057990,20734171736,20734171736,7905620580]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r241,lp9d0303b609r153,lp9d0303b609r225,lp9d0303b609r250,lp9d0303b609r311,lp9d0303b609r313,lp9d0303b609r235],[10,300000000000,114683164710,53631226656,20815464422,44708955374,45624585685,19505683975,1000,4405423180,6595343490,38227731570,86927478408,31684495203,7878057990,20734171736,20734171736,7905620580]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r241,lp9d0303b609r153,lp9d0303b609r225,lp9d0303b609r250,lp9d0303b609r311,lp9d0303b609r314,lp9d0303b609r235],[10,300000000000,114683164710,53631226656,20815464422,44708955374,45624585685,19505683975,1000,4405423180,6595343490,38227731570,86927478408,31684495203,7878057990,20734171736,20734171736,7905620580]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r166,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r145,lp9d0303b609r241,lp9d0303b609r158,lp9d0303b609r225,lp9d0303b609r226,lp9d0303b609r315,lp9d0303b609r227,lp9d0303b609r311,lp9d0303b609r229],[3,90000000000,34404949413,31516704492,5838920832,7835670513,300,1321626954,1978603047,5659460736,9453669588,11703410385,6313471460,15972169865,2363417397,4776429468,2363417397,2371686174]⟩,⟨[lp9d0303b609r205,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r26,lp9d0303b609r240,lp9d0303b609r32,lp9d0303b609r207,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r241,lp9d0303b609r208,lp9d0303b609r225,lp9d0303b609r152,lp9d0303b609r315,lp9d0303b609r214,lp9d0303b609r316,lp9d0303b609r311],[10,114683164710,53631226656,20815464422,44708955374,45624585685,19505683975,1000,4405423180,6595343490,38227731570,300000000000,31684495203,2955127414,4922930576,386927478408,7905620580,20734171736]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r206,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r143,lp9d0303b609r144,lp9d0303b609r241,lp9d0303b609r317,lp9d0303b609r318,lp9d0303b609r153,lp9d0303b609r255,lp9d0303b609r257,lp9d0303b609r234,lp9d0303b609r235,lp9d0303b609r319,lp9d0303b609r320,lp9d0303b609r233],[8,240000000000,6302446392,103775827044,800,3524338544,5276274792,11976975736,14396649468,14396649468,72471239700,41440352838,-67813978042,12917902829,6324496464,133186884606,130745837128,55815628560]⟩,⟨[lp9d0303b609r205,lp9d0303b609r141,lp9d0303b609r165,lp9d0303b609r9,lp9d0303b609r32,lp9d0303b609r151,lp9d0303b609r244,lp9d0303b609r321,lp9d0303b609r257,lp9d0303b609r227,lp9d0303b609r263,lp9d0303b609r152,lp9d0303b609r264,lp9d0303b609r265,lp9d0303b609r280,lp9d0303b609r233,lp9d0303b609r80,lp9d0303b609r322],[4,120000000000,240660064268,80356671815,10447560684,400,1102634923,76656913584,81057220252,193692798696,-12701750131,3151223196,659534349,3162248232,190386491716,39277934394,88869193544,76656913584]⟩]
private theorem lp9d0303b609k21:FQ.allOk 17 lp9d0303b609c21=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x178:MixRules62 .psi 1024 ⟨20720176419,23332066590,-22217298386,3901136795,14630567735,-18531688529,-3162248264,0,30000000000,30000005000,440542318,659534349,-7894589548,100,787805799,0,0⟩ 790562058:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp9d0303b609k10 0 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp9d0303b609k10 1 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp9d0303b609k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp9d0303b609k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ez ezr erz z0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.pay.floor ez ezr erz z0x0 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp9d0303b609k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.cz av ez ezr erz z0x0 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.b0 av ez ezr erz z0x0 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ezr erz z0x0 d1x0 d2x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.limit ut erz z0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 2 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 3 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 4 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 5 ζ h.q.hc h.q.hL h.q.hr h.b0 h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 2 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 3 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 7 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 d1x0 d2x1 d3x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 10 ζ h.q.hc h.q.hL h.q.hr h.b0 h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x2 d2x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz re ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 re ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k12 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 0 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 1 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.pay.pole.1 un ez ezr erz hz.hw z0x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 2 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 3 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 10 ζ h.q.hc h.q.hL h.q.hr h.b0 h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 0 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 0 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.pay.pole.1 un ez ezr erz hz.hw z0x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 2 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 3 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 4 ζ h.q.hc h.q.hL h.q.hr h.b0 h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9d0303b609k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k13 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp9d0303b609k6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp9d0303b609k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ez ezr erz z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp9d0303b609k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.cz av ez ezr erz z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ut ez ezr erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp9d0303b609k6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp9d0303b609k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k14 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ez ezr erz z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp9d0303b609k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz av ez ezr erz z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ut ez ezr erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp9d0303b609k10 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp9d0303b609k10 3 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos ut uv uk ez kz kwz z0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp9d0303b609k10 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz d0x0 d0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 7 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv uk cm hg ie d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 8 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp9d0303b609k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 9 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 10 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 11 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp9d0303b609k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp9d0303b609k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 12 ζ h.q.hi h.b0 h.cz h.pay.pos um ut cm hg ie ef gr her z0x0 d0x1 d1x2
    ·exact False.elim (FQ.f3 lp9d0303b609k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp9d0303b609k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 5 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm hg ie her hw d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 6 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm hg ie her hw z0x0 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 7 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm hg ie her hw z0x0 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp9d0303b609k21 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs hL d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp9d0303b609k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp9d0303b609k21 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 9 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax1 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp9d0303b609k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp9d0303b609k21 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 10 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie hs g0x0 wax1 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp9d0303b609k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp9d0303b609k21 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un av uk hs rv lmu g0x0 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 13 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 uk ur ie hs rv g0x0 wax0 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9d0303b609k21 4 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 11 ζ h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 uk ur cm ie hs rv lmu2 g0x0 y2 d0x0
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
   ·exact False.elim (FQ.f8 lp9d0303b609k6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp9d0303b609k6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 12 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 w (1126) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 13 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 d0x1 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 d0x1 d2x1 d2x2
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k17 15 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (358) with d1x0|d1x0
     ·rcases step53 r (716) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp9d0303b609k6 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9d0303b609k21 5 ζ h.q.hc h.q.hL h.b0 h.cz h.pay.pos h.pay.pole.1 av yn ya hg la high.eq wax0 d0x2 d1x0 d2x0 d3x0
       ·exact False.elim (FQ.f9 lp9d0303b609k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d1x0 d3x2)
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k15 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 d0x2 d1x0 d2x0
      ·rcases step53 r (718) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp9d0303b609k7 1 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x0 d2x2 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9d0303b609k16 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos uv g0x0 wax0 d0x2 d2x0 d2x1 d3x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp9d0303b609k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (341) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (343) with d4x0|d4x0
        ·rcases step53 r (682) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lp9d0303b609k4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases splitGap53 h.modT (by decide) (342) with d8x0|d8x0
            ·rcases step53 p (1346) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 0 ζ h.q.hc h.b0 h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d9x0
             ·rcases step53 k (853) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 1 ζ h.q.hc h.b0 h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 2 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz g0x0 wax1 d1x1 d2x0 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d10x0
            ·rcases step53 k (853) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 3 ζ h.q.hc h.b0 h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 4 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz g0x0 wax1 d1x1 d2x0 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0
           ·exact False.elim (FQ.f6 lp9d0303b609k4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
          ·exact False.elim (FQ.f1 lp9d0303b609k0 0 d0x0 d6x4)
        ·rcases step53 r (682) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lp9d0303b609k4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 p (1310) with d8x0|d8x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·exact False.elim (FQ.f8 lp9d0303b609k6 6 h.pay.floor high.eq high.w5 g0x0 wax0 d3x0 d5x0 d8x0 d9x0)
             ·rcases step53 T (1379) with d10x0|d10x0
              ·rcases step53 p (1295) with d11x0|d11x0
               ·exact False.elim (FQ.f11 lp9d0303b609k9 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d1x1 d3x0 d5x0 d10x0 d11x0)
               ·rcases step53 k (852) with d12x0|d12x0
                ·exact False.elim (FQ.f8 lp9d0303b609k6 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d12x0)
                ·exact False.elim (FQ.f10 lp9d0303b609k8 0 h.q.he.2 un high.eq g0x0 wax0 d1x1 d3x0 d8x0 d9x0 d10x0 d12x0)
              ·rcases step53 k (852) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lp9d0303b609k6 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 5 ζ h.q.hc h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d5x0 d6x0 d7x0 d9x0 d11x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 6 ζ h.q.hc h.b0 h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 7 ζ h.q.hc h.b0 h.cz ie lm high.eq g0x0 wax0 wax1 d2x2 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0
           ·exact False.elim (FQ.f6 lp9d0303b609k4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
          ·exact False.elim (FQ.f2 lp9d0303b609k1 3 un d4x0 d6x4)
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 p (1328) with d5x0|d5x0
         ·rcases step53 T (1364) with d6x0|d6x0
          ·rcases step53 k (853) with d7x0|d7x0
           ·exact False.elim (FQ.f11 lp9d0303b609k9 1 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d5x0 d6x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 8 ζ h.q.hc h.b0 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0
          ·rcases step53 k (853) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 9 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 10 ζ h.q.hc h.q.he.2 h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
         ·rcases step53 k (853) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 11 ζ h.q.hc h.q.hv.1 h.b0 h.cz ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9d0303b609k21 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ay high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d7x0 d8x0
            ·rcases step53 T (1371) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 12 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d6x0 d7x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 13 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor high.eq g0x0 wax0 wax1 d2x2 d3x0 d4x0 d6x0 d7x0 d9x0
           ·exact False.elim (FQ.f1 lp9d0303b609k0 0 d0x0 d7x4)
        ·rcases step53 k (853) with d5x0|d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
          ·exact False.elim (FQ.f9 lp9d0303b609k7 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d3x0 d5x0 d6x0)
          ·rcases step53 r (684) with d7x0|d7x0
           ·exact False.elim (FQ.f7 lp9d0303b609k5 0 h.q.hv.1 ya hg ie lm d3x0 d6x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 14 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d5x0 d7x0
         ·rcases step53 r (684) with d6x0|d6x0
          ·exact False.elim (FQ.f5 lp9d0303b609k3 0 hg high.eq wax0 d4x2 d5x0 d6x0)
          ·rcases splitGap53 h.q.hp (by decide) (342) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k18 15 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d5x0 d7x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
      ·rcases step53 r (682) with d3x0|d3x0
       ·exact False.elim (FQ.f7 lp9d0303b609k5 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 p (3358) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lp9d0303b609k7 3 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d2x0 d5x0)
         ·rcases step53 k (853) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 1 ζ h.q.hc h.b0 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 2 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz ut g0x0 wax1 d0x0 d0x3 d1x0 d1x2 d2x0 d3x0 d4x0 d6x0
        ·exact False.elim (FQ.f7 lp9d0303b609k5 2 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d2x0 d4x0 d4x1)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·exact False.elim (FQ.f1 lp9d0303b609k0 1 d0x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x3 d1x2 d2x0 d3x0 d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
         ·exact False.elim (FQ.f2 lp9d0303b609k1 4 ay d4x1 d5x0)
         ·rcases step53 p (3389) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 4 ζ h.q.hc h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x2 d2x0 d3x0 d4x3 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x2 d3x0 d4x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 6 ζ h.q.hc h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x2 d2x0 d3x0 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 7 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x3 d1x2 d2x0 d3x0 d3x1 d3x5
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (853) with d3x0|d3x0
       ·exact False.elim (FQ.f8 lp9d0303b609k6 8 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 8 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz ut hg high.eq wax0 wax1 d0x0 d0x2 d0x3 d1x2 d2x0 d3x0
      ·exact False.elim (FQ.f6 lp9d0303b609k4 2 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp9d0303b609k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·rcases splitGap53 h.q.hp (by decide) (341) with d3x0|d3x0
        ·rcases splitGap53 h.modT (by decide) (855) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 10 ζ h.q.hc h.q.hL h.q.ha h.b0 h.cz av ie lm high.eq high.w2 g0x0 wax0 d1x1 d2x1 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 11 ζ h.q.hc h.q.hL h.q.ha h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 d2x1 d3x0 d4x0
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ie lm high.eq g0x0 wax0 d1x1 d2x1 d3x0 d4x0
         ·rcases step53 k (1109) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 13 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 d1x1 d2x1 d3x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 eq7 d1x1 d2x1 d4x0 d4x2 d5x0
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k19 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz ut ie high.eq high.w2 g0x0 wax0 d0x0 d0x3 d1x1 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k20 0 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie high.eq g0x0 wax0 d0x0 d0x1 d0x2 d0x3 d1x1 d2x0
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k20 1 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1 d2x0
       ·exact False.elim (FQ.f6 lp9d0303b609k4 2 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k20 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k20 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp9d0303b609k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k20 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k20 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k20 5 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k20 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k20 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k20 7 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq high.w2 g0x0 g0x1 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k20 8 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq high.w2 g0x0 g0x1 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp9d0303b609k20 9 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x178

section ProofsLocalPay72PriceProofG25663x227tr0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpe36efc9ef6r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpe36efc9ef6r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpe36efc9ef6r2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lpe36efc9ef6r3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lpe36efc9ef6r4:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lpe36efc9ef6r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lpe36efc9ef6r6:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def lpe36efc9ef6r7:FQ.R:=.le (.v 1) (.mul (2) (.k 256))
private noncomputable def lpe36efc9ef6r8:FQ.R:=.le (.v 1) (.mul (3) (.k 256))
private noncomputable def lpe36efc9ef6r9:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpe36efc9ef6r10:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lpe36efc9ef6r11:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpe36efc9ef6r12:FQ.R:=.le (.v 1) (.k 355)
private noncomputable def lpe36efc9ef6r13:FQ.R:=.le (.mul (4) (.add (.k 88) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpe36efc9ef6r14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpe36efc9ef6r15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpe36efc9ef6r16:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpe36efc9ef6r17:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def lpe36efc9ef6r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def lpe36efc9ef6r19:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpe36efc9ef6r20:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpe36efc9ef6r21:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpe36efc9ef6r22:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpe36efc9ef6r23:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpe36efc9ef6r24:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lpe36efc9ef6r25:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lpe36efc9ef6r26:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpe36efc9ef6r27:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lpe36efc9ef6r28:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lpe36efc9ef6r29:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lpe36efc9ef6r30:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lpe36efc9ef6r31:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lpe36efc9ef6r32:FQ.R:=.le (.v 3) (.k 170)
private noncomputable def lpe36efc9ef6r33:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpe36efc9ef6r34:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def lpe36efc9ef6r35:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpe36efc9ef6r36:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lpe36efc9ef6r37:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lpe36efc9ef6r38:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpe36efc9ef6r39:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpe36efc9ef6r40:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lpe36efc9ef6r41:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lpe36efc9ef6r42:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lpe36efc9ef6r43:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def lpe36efc9ef6r44:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpe36efc9ef6r45:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpe36efc9ef6r46:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lpe36efc9ef6r47:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpe36efc9ef6r48:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lpe36efc9ef6r49:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpe36efc9ef6r50:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lpe36efc9ef6r51:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpe36efc9ef6r52:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 84))
private noncomputable def lpe36efc9ef6r53:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpe36efc9ef6r54:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpe36efc9ef6r55:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpe36efc9ef6r56:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpe36efc9ef6r57:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lpe36efc9ef6r58:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lpe36efc9ef6r59:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def lpe36efc9ef6r60:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lpe36efc9ef6r61:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpe36efc9ef6r62:FQ.R:=.le (.v 6) (.k 172)
private noncomputable def lpe36efc9ef6r63:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpe36efc9ef6r64:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpe36efc9ef6r65:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpe36efc9ef6r66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def lpe36efc9ef6r67:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpe36efc9ef6r68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 256))
private noncomputable def lpe36efc9ef6r69:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpe36efc9ef6r70:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpe36efc9ef6r71:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lpe36efc9ef6r72:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpe36efc9ef6r73:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpe36efc9ef6r74:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lpe36efc9ef6r75:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lpe36efc9ef6r76:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lpe36efc9ef6r77:FQ.R:=.le (.v 4) (.k 165)
private noncomputable def lpe36efc9ef6r78:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lpe36efc9ef6r79:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lpe36efc9ef6r80:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lpe36efc9ef6r81:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lpe36efc9ef6r82:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 256))
private noncomputable def lpe36efc9ef6r83:FQ.R:=.le (.v 7) (.k 212)
private noncomputable def lpe36efc9ef6r84:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lpe36efc9ef6r85:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lpe36efc9ef6r86:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpe36efc9ef6r87:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def lpe36efc9ef6r88:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def lpe36efc9ef6r89:FQ.R:=.le (.sub (.v 7) (.v 4)) (.mul (2) (.k 85))
private noncomputable def lpe36efc9ef6r90:FQ.R:=.le (.v 5) (.k 283)
private noncomputable def lpe36efc9ef6r91:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 0)
private noncomputable def lpe36efc9ef6r92:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpe36efc9ef6r93:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 7)
private noncomputable def lpe36efc9ef6r94:FQ.R:=.le (.v 5) (.k 286)
private noncomputable def lpe36efc9ef6r95:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lpe36efc9ef6r96:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lpe36efc9ef6r97:FQ.R:=.eq (.v 1) (.k 256)
private noncomputable def lpe36efc9ef6r98:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def lpe36efc9ef6r99:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def lpe36efc9ef6r100:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpe36efc9ef6r101:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def lpe36efc9ef6r102:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpe36efc9ef6r103:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpe36efc9ef6r104:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lpe36efc9ef6r105:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpe36efc9ef6r106:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 256))
private noncomputable def lpe36efc9ef6r107:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 114))
private noncomputable def lpe36efc9ef6r108:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpe36efc9ef6r109:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lpe36efc9ef6r110:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lpe36efc9ef6r111:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 256))
private noncomputable def lpe36efc9ef6r112:FQ.R:=.le (.v 8) (.k 230)
private noncomputable def lpe36efc9ef6r113:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lpe36efc9ef6r114:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def lpe36efc9ef6r115:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def lpe36efc9ef6r116:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 256))
private noncomputable def lpe36efc9ef6r117:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 89))
private noncomputable def lpe36efc9ef6r118:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lpe36efc9ef6r119:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lpe36efc9ef6r120:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lpe36efc9ef6r121:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lpe36efc9ef6r122:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpe36efc9ef6r123:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lpe36efc9ef6r124:FQ.R:=.le (.v 8) (.k 213)
private noncomputable def lpe36efc9ef6r125:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lpe36efc9ef6r126:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lpe36efc9ef6r127:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def lpe36efc9ef6r128:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lpe36efc9ef6r129:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lpe36efc9ef6r130:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpe36efc9ef6r131:FQ.R:=.le (.v 8) (.k 798)
private noncomputable def lpe36efc9ef6r132:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lpe36efc9ef6r133:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def lpe36efc9ef6r134:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lpe36efc9ef6r135:FQ.R:=.eq (.v 5) (.k 256)
private noncomputable def lpe36efc9ef6r136:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpe36efc9ef6r137:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lpe36efc9ef6r138:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 85))
private noncomputable def lpe36efc9ef6r139:FQ.R:=.le (.v 10) (.k 283)
private noncomputable def lpe36efc9ef6r140:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lpe36efc9ef6r141:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 1))) (.mul (4) (.k 88))
private noncomputable def lpe36efc9ef6r142:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def lpe36efc9ef6r143:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 7)) (.v 4))) (.mul (6) (.k 256))
private noncomputable def lpe36efc9ef6r144:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 4))) (.v 6)) (.v 0))) (.mul (4) (.v 9))) (.mul (10) (.v 3))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lpe36efc9ef6r145:FQ.R:=.le (.sub (.v 7) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpe36efc9ef6r146:FQ.R:=.le (.v 9) (.k 352)
private noncomputable def lpe36efc9ef6r147:FQ.R:=.le (.v 10) (.k 286)
private noncomputable def lpe36efc9ef6r148:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 8)
private noncomputable def lpe36efc9ef6r149:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpe36efc9ef6r150:FQ.R:=.le (.v 10) (.k 304)
private noncomputable def lpe36efc9ef6r151:FQ.R:=.le (.v 9) (.k 340)
private noncomputable def lpe36efc9ef6r152:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (36564243059) (.sub (.v 0) (.v 1))) (.mul (32112470245) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (6762262452) (.v 3))) (.mul (25595252838) (.sub (.v 4) (.v 5)))) (.mul (-32357514890) (.v 6))) (.mul (-5511116798) (.sub (.v 7) (.v 5)))) (.mul (809583557) (.v 8))) (.mul (798098997) (.v 9))) (.mul (1175661408) (.v 10))) (.mul (10) (.v 11))) (.mul (1394503728) (.v 12))) (.mul (1377784248) (.v 13))) (.k 0)
private noncomputable def lpe36efc9ef6r153:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpe36efc9ef6r154:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpe36efc9ef6r155:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpe36efc9ef6r156:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpe36efc9ef6r157:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpe36efc9ef6r158:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpe36efc9ef6r159:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpe36efc9ef6r160:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpe36efc9ef6r161:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpe36efc9ef6r162:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpe36efc9ef6r163:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpe36efc9ef6r164:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpe36efc9ef6r165:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpe36efc9ef6r166:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lpe36efc9ef6r167:FQ.R:=.le (.mul (0) (.k 256)) (.v 13)
private noncomputable def lpe36efc9ef6r168:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lpe36efc9ef6r169:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpe36efc9ef6r170:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpe36efc9ef6r171:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpe36efc9ef6r172:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpe36efc9ef6r173:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpe36efc9ef6r174:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpe36efc9ef6r175:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lpe36efc9ef6r176:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def lpe36efc9ef6r177:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def lpe36efc9ef6r178:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lpe36efc9ef6r179:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpe36efc9ef6r180:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpe36efc9ef6r181:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def lpe36efc9ef6r182:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def lpe36efc9ef6r183:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpe36efc9ef6r184:FQ.R:=.le (.mul (-3) (.k 256)) (.v 13)
private noncomputable def lpe36efc9ef6r185:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 130))
private noncomputable def lpe36efc9ef6r186:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 14)
private noncomputable def lpe36efc9ef6r187:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpe36efc9ef6r188:FQ.R:=.le (.mul (4) (.add (.k 130) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpe36efc9ef6r189:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpe36efc9ef6r190:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpe36efc9ef6r191:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpe36efc9ef6r192:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lpe36efc9ef6r193:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpe36efc9ef6r194:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lpe36efc9ef6r195:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpe36efc9ef6r196:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def lpe36efc9ef6r197:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpe36efc9ef6r198:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpe36efc9ef6r199:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpe36efc9ef6r200:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpe36efc9ef6r201:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpe36efc9ef6r202:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpe36efc9ef6r203:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpe36efc9ef6r204:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpe36efc9ef6r205:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpe36efc9ef6r206:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpe36efc9ef6r207:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpe36efc9ef6r208:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpe36efc9ef6r209:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpe36efc9ef6r210:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpe36efc9ef6r211:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpe36efc9ef6r212:FQ.R:=.le (.v 14) (.mul (2) (.v 4))
private noncomputable def lpe36efc9ef6r213:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpe36efc9ef6r214:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpe36efc9ef6r215:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpe36efc9ef6r216:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpe36efc9ef6r217:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lpe36efc9ef6r218:FQ.R:=.le (.mul (-6) (.k 256)) (.v 13)
private noncomputable def lpe36efc9ef6r219:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpe36efc9ef6r220:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (36564243059) (.sub (.v 0) (.v 1))) (.mul (32112470245) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (6762262452) (.v 3))) (.mul (25595252838) (.sub (.v 4) (.v 5)))) (.mul (-32357514890) (.v 6))) (.mul (-5511116798) (.sub (.v 7) (.v 5)))) (.mul (809583557) (.v 8))) (.mul (32602562655) (.v 6))) (.mul (798098997) (.v 9))) (.mul (1175661408) (.v 10))) (.mul (-13844720202) (.v 11))) (.mul (10) (.v 12))) (.mul (1394503728) (.v 13))) (.mul (1377784248) (.v 14))) (.k 0)
private noncomputable def lpe36efc9ef6r221:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lpe36efc9ef6r222:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpe36efc9ef6r223:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lpe36efc9ef6r224:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpe36efc9ef6r225:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpe36efc9ef6r226:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def lpe36efc9ef6r227:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lpe36efc9ef6r228:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpe36efc9ef6r229:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lpe36efc9ef6r230:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpe36efc9ef6r231:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lpe36efc9ef6r232:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lpe36efc9ef6r233:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpe36efc9ef6r234:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lpe36efc9ef6r235:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpe36efc9ef6r236:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpe36efc9ef6r237:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpe36efc9ef6r238:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lpe36efc9ef6r239:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lpe36efc9ef6r240:FQ.R:=.le (.mul (6) (.k 256)) (.v 14)
private noncomputable def lpe36efc9ef6r241:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lpe36efc9ef6r242:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def lpe36efc9ef6r243:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpe36efc9ef6r244:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe36efc9ef6r245:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lpe36efc9ef6r246:FQ.R:=.le (.mul (0) (.k 256)) (.v 14)
private noncomputable def lpe36efc9ef6r247:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe36efc9ef6r248:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpe36efc9ef6r249:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpe36efc9ef6r250:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpe36efc9ef6r251:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpe36efc9ef6r252:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpe36efc9ef6r253:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpe36efc9ef6r254:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def lpe36efc9ef6r255:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpe36efc9ef6r256:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpe36efc9ef6r257:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpe36efc9ef6r258:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lpe36efc9ef6r259:FQ.R:=.le (.v 15) (.k 256)
private noncomputable def lpe36efc9ef6r260:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lpe36efc9ef6r261:FQ.R:=.le (.v 15) (.mul (2) (.k 256))
private noncomputable def lpe36efc9ef6r262:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lpe36efc9ef6r263:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpe36efc9ef6r264:FQ.R:=.le (.sub (.v 15) (.k 256)) (.v 13)
private noncomputable def lpe36efc9ef6r265:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 15))) (.v 14)
private noncomputable def lpe36efc9ef6r266:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpe36efc9ef6r267:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lpe36efc9ef6r268:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lpe36efc9ef6r269:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def lpe36efc9ef6r270:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 115))
private noncomputable def lpe36efc9ef6r271:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpe36efc9ef6r272:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpe36efc9ef6r273:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpe36efc9ef6r274:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpe36efc9ef6r275:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpe36efc9ef6r276:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lpe36efc9ef6r277:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lpe36efc9ef6r278:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lpe36efc9ef6r279:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpe36efc9ef6r280:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpe36efc9ef6r281:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def lpe36efc9ef6r282:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpe36efc9ef6r283:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpe36efc9ef6r284:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpe36efc9ef6r285:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def lpe36efc9ef6r286:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def lpe36efc9ef6r287:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 87))
private noncomputable def lpe36efc9ef6r288:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def lpe36efc9ef6r289:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lpe36efc9ef6r290:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def lpe36efc9ef6r291:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def lpe36efc9ef6r292:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpe36efc9ef6r293:FQ.R:=.le (.add (.k 283) (.k 1)) (.v 9)
private noncomputable def lpe36efc9ef6r294:FQ.R:=.le (.add (.k 286) (.k 1)) (.v 9)
private noncomputable def lpe36efc9ef6r295:FQ.R:=.le (.add (.k 352) (.k 1)) (.v 10)
private noncomputable def lpe36efc9ef6r296:FQ.R:=.le (.v 9) (.k 304)
private noncomputable def lpe36efc9ef6r297:FQ.R:=.le (.v 10) (.k 340)
private noncomputable def lpe36efc9ef6r298:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lpe36efc9ef6r299:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpe36efc9ef6r300:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe36efc9ef6r301:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def lpe36efc9ef6r302:FQ.R:=.le (.add (.k 304) (.k 1)) (.v 9)
private noncomputable def lpe36efc9ef6r303:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def lpe36efc9ef6r304:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lpe36efc9ef6r305:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lpe36efc9ef6r306:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lpe36efc9ef6r307:FQ.R:=.le (.v 9) (.k 825)
private noncomputable def lpe36efc9ef6r308:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lpe36efc9ef6r309:FQ.R:=.le (.add (.k 825) (.k 1)) (.v 9)
private noncomputable def lpe36efc9ef6r310:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpe36efc9ef6r311:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpe36efc9ef6r312:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lpe36efc9ef6r313:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpe36efc9ef6r314:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpe36efc9ef6r315:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lpe36efc9ef6r316:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 256))
private noncomputable def lpe36efc9ef6r317:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 256))
private noncomputable def lpe36efc9ef6r318:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpe36efc9ef6r319:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpe36efc9ef6r320:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 256))
private noncomputable def lpe36efc9ef6r321:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 256))
private noncomputable def lpe36efc9ef6r322:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpe36efc9ef6r323:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lpe36efc9ef6r324:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lpe36efc9ef6r325:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lpe36efc9ef6r326:FQ.R:=.le (.v 16) (.mul (3) (.k 256))
private noncomputable def lpe36efc9ef6r327:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lpe36efc9ef6r328:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 16))) (.v 14)
@[reducible] private noncomputable def lpe36efc9ef6c0:List FQ.C:=[⟨[lpe36efc9ef6r0,lpe36efc9ef6r1],[1,1]⟩,⟨[lpe36efc9ef6r1,lpe36efc9ef6r0],[1,1]⟩,⟨[lpe36efc9ef6r2,lpe36efc9ef6r3],[1,1]⟩]
private theorem lpe36efc9ef6k0:FQ.allOk 1 lpe36efc9ef6c0=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c1:List FQ.C:=[⟨[lpe36efc9ef6r4,lpe36efc9ef6r5,lpe36efc9ef6r6],[4,1,1]⟩,⟨[lpe36efc9ef6r4,lpe36efc9ef6r5,lpe36efc9ef6r7],[4,1,1]⟩,⟨[lpe36efc9ef6r4,lpe36efc9ef6r5,lpe36efc9ef6r8],[4,1,1]⟩,⟨[lpe36efc9ef6r1,lpe36efc9ef6r9,lpe36efc9ef6r10],[2,1,1]⟩,⟨[lpe36efc9ef6r11,lpe36efc9ef6r12,lpe36efc9ef6r13],[2,1,1]⟩]
private theorem lpe36efc9ef6k1:FQ.allOk 2 lpe36efc9ef6c1=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c2:List FQ.C:=[⟨[lpe36efc9ef6r14,lpe36efc9ef6r15],[1,1]⟩,⟨[lpe36efc9ef6r16,lpe36efc9ef6r17],[1,1]⟩,⟨[lpe36efc9ef6r18,lpe36efc9ef6r19],[1,1]⟩,⟨[lpe36efc9ef6r19,lpe36efc9ef6r18],[1,1]⟩,⟨[lpe36efc9ef6r20,lpe36efc9ef6r21,lpe36efc9ef6r22,lpe36efc9ef6r23],[3,1,1,2]⟩]
private theorem lpe36efc9ef6k2:FQ.allOk 3 lpe36efc9ef6c2=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c3:List FQ.C:=[⟨[lpe36efc9ef6r20,lpe36efc9ef6r24,lpe36efc9ef6r25,lpe36efc9ef6r26,lpe36efc9ef6r27],[3,2,1,1,2]⟩]
private theorem lpe36efc9ef6k3:FQ.allOk 4 lpe36efc9ef6c3=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c4:List FQ.C:=[⟨[lpe36efc9ef6r11,lpe36efc9ef6r28,lpe36efc9ef6r29,lpe36efc9ef6r30,lpe36efc9ef6r31,lpe36efc9ef6r32],[2,2,-1,1,1,4]⟩]
private theorem lpe36efc9ef6k4:FQ.allOk 5 lpe36efc9ef6c4=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c5:List FQ.C:=[⟨[lpe36efc9ef6r20,lpe36efc9ef6r28,lpe36efc9ef6r33,lpe36efc9ef6r34,lpe36efc9ef6r35,lpe36efc9ef6r36,lpe36efc9ef6r37],[10,12,-6,1,-6,2,10]⟩,⟨[lpe36efc9ef6r11,lpe36efc9ef6r38,lpe36efc9ef6r39,lpe36efc9ef6r40,lpe36efc9ef6r41,lpe36efc9ef6r42,lpe36efc9ef6r43],[3,2,3,4,1,1,6]⟩,⟨[lpe36efc9ef6r20,lpe36efc9ef6r44,lpe36efc9ef6r45,lpe36efc9ef6r40,lpe36efc9ef6r46,lpe36efc9ef6r47,lpe36efc9ef6r48],[5,3,3,4,1,6,3]⟩,⟨[lpe36efc9ef6r20,lpe36efc9ef6r44,lpe36efc9ef6r45,lpe36efc9ef6r49,lpe36efc9ef6r50,lpe36efc9ef6r51,lpe36efc9ef6r52],[5,3,3,3,4,1,6]⟩,⟨[lpe36efc9ef6r20,lpe36efc9ef6r44,lpe36efc9ef6r53,lpe36efc9ef6r54,lpe36efc9ef6r55,lpe36efc9ef6r56],[2,1,1,1,-3,1]⟩]
private theorem lpe36efc9ef6k5:FQ.allOk 6 lpe36efc9ef6c5=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c6:List FQ.C:=[⟨[lpe36efc9ef6r11,lpe36efc9ef6r57,lpe36efc9ef6r40,lpe36efc9ef6r58,lpe36efc9ef6r59,lpe36efc9ef6r60,lpe36efc9ef6r61,lpe36efc9ef6r62],[3,3,4,3,1,2,3,8]⟩]
private theorem lpe36efc9ef6k6:FQ.allOk 7 lpe36efc9ef6c6=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c7:List FQ.C:=[⟨[lpe36efc9ef6r11,lpe36efc9ef6r44,lpe36efc9ef6r45,lpe36efc9ef6r49,lpe36efc9ef6r63,lpe36efc9ef6r64,lpe36efc9ef6r65,lpe36efc9ef6r66,lpe36efc9ef6r67],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpe36efc9ef6r11,lpe36efc9ef6r44,lpe36efc9ef6r45,lpe36efc9ef6r49,lpe36efc9ef6r63,lpe36efc9ef6r64,lpe36efc9ef6r65,lpe36efc9ef6r68,lpe36efc9ef6r67],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpe36efc9ef6r11,lpe36efc9ef6r44,lpe36efc9ef6r45,lpe36efc9ef6r49,lpe36efc9ef6r63,lpe36efc9ef6r64,lpe36efc9ef6r65,lpe36efc9ef6r69,lpe36efc9ef6r67],[1,51,43,2,2,1,4,1,1]⟩,⟨[lpe36efc9ef6r11,lpe36efc9ef6r38,lpe36efc9ef6r39,lpe36efc9ef6r49,lpe36efc9ef6r70,lpe36efc9ef6r71,lpe36efc9ef6r72,lpe36efc9ef6r73,lpe36efc9ef6r74],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpe36efc9ef6r11,lpe36efc9ef6r38,lpe36efc9ef6r39,lpe36efc9ef6r49,lpe36efc9ef6r70,lpe36efc9ef6r71,lpe36efc9ef6r72,lpe36efc9ef6r73,lpe36efc9ef6r75],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpe36efc9ef6r11,lpe36efc9ef6r38,lpe36efc9ef6r39,lpe36efc9ef6r49,lpe36efc9ef6r70,lpe36efc9ef6r71,lpe36efc9ef6r73,lpe36efc9ef6r76,lpe36efc9ef6r77],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[lpe36efc9ef6r11,lpe36efc9ef6r38,lpe36efc9ef6r78,lpe36efc9ef6r79,lpe36efc9ef6r80,lpe36efc9ef6r81,lpe36efc9ef6r82,lpe36efc9ef6r83],[12,8,4,4,12,8,-3,12]⟩,⟨[lpe36efc9ef6r84,lpe36efc9ef6r85,lpe36efc9ef6r86,lpe36efc9ef6r87,lpe36efc9ef6r88,lpe36efc9ef6r89,lpe36efc9ef6r90,lpe36efc9ef6r91,lpe36efc9ef6r92],[3,3,1,10,1,5,3,28,98]⟩,⟨[lpe36efc9ef6r84,lpe36efc9ef6r85,lpe36efc9ef6r86,lpe36efc9ef6r87,lpe36efc9ef6r88,lpe36efc9ef6r89,lpe36efc9ef6r93,lpe36efc9ef6r94,lpe36efc9ef6r92],[5,5,11,54,-10,27,28,5,210]⟩,⟨[lpe36efc9ef6r95,lpe36efc9ef6r96,lpe36efc9ef6r97,lpe36efc9ef6r98,lpe36efc9ef6r99,lpe36efc9ef6r100,lpe36efc9ef6r26,lpe36efc9ef6r101],[12,36,24,-9,4,4,28,36]⟩]
private theorem lpe36efc9ef6k7:FQ.allOk 8 lpe36efc9ef6c7=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c8:List FQ.C:=[⟨[lpe36efc9ef6r20,lpe36efc9ef6r44,lpe36efc9ef6r45,lpe36efc9ef6r49,lpe36efc9ef6r102,lpe36efc9ef6r103,lpe36efc9ef6r104,lpe36efc9ef6r105,lpe36efc9ef6r106,lpe36efc9ef6r107],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lpe36efc9ef6r11,lpe36efc9ef6r44,lpe36efc9ef6r39,lpe36efc9ef6r108,lpe36efc9ef6r71,lpe36efc9ef6r109,lpe36efc9ef6r110,lpe36efc9ef6r111,lpe36efc9ef6r112,lpe36efc9ef6r113],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lpe36efc9ef6r20,lpe36efc9ef6r44,lpe36efc9ef6r39,lpe36efc9ef6r49,lpe36efc9ef6r50,lpe36efc9ef6r114,lpe36efc9ef6r115,lpe36efc9ef6r116,lpe36efc9ef6r117,lpe36efc9ef6r100],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[lpe36efc9ef6r11,lpe36efc9ef6r118,lpe36efc9ef6r119,lpe36efc9ef6r120,lpe36efc9ef6r121,lpe36efc9ef6r87,lpe36efc9ef6r122,lpe36efc9ef6r123,lpe36efc9ef6r124,lpe36efc9ef6r125],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[lpe36efc9ef6r20,lpe36efc9ef6r44,lpe36efc9ef6r45,lpe36efc9ef6r126,lpe36efc9ef6r81,lpe36efc9ef6r127,lpe36efc9ef6r128,lpe36efc9ef6r129,lpe36efc9ef6r130,lpe36efc9ef6r131],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lpe36efc9ef6k8:FQ.allOk 9 lpe36efc9ef6c8=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c9:List FQ.C:=[⟨[lpe36efc9ef6r11,lpe36efc9ef6r44,lpe36efc9ef6r132,lpe36efc9ef6r133,lpe36efc9ef6r134,lpe36efc9ef6r135,lpe36efc9ef6r136,lpe36efc9ef6r137,lpe36efc9ef6r138,lpe36efc9ef6r139,lpe36efc9ef6r140,lpe36efc9ef6r141],[21,6,21,55,180,140,-30,3,49,3,19,12]⟩,⟨[lpe36efc9ef6r20,lpe36efc9ef6r24,lpe36efc9ef6r49,lpe36efc9ef6r142,lpe36efc9ef6r135,lpe36efc9ef6r143,lpe36efc9ef6r144,lpe36efc9ef6r145,lpe36efc9ef6r146,lpe36efc9ef6r147,lpe36efc9ef6r27,lpe36efc9ef6r148],[20,192,40,20,40,15,4,40,16,4,192,220]⟩,⟨[lpe36efc9ef6r11,lpe36efc9ef6r44,lpe36efc9ef6r132,lpe36efc9ef6r133,lpe36efc9ef6r134,lpe36efc9ef6r149,lpe36efc9ef6r135,lpe36efc9ef6r136,lpe36efc9ef6r137,lpe36efc9ef6r150,lpe36efc9ef6r151,lpe36efc9ef6r124],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
private theorem lpe36efc9ef6k9:FQ.allOk 11 lpe36efc9ef6c9=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c10:List FQ.C:=[⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r11,lpe36efc9ef6r154,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r160,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r163,lpe36efc9ef6r164,lpe36efc9ef6r165],[1,809583557,7481574605,80,4451772814,10,798098997,1175661408,7726619810,12357516390,7726619730,12273378770,-6762262132,1394503728,1377784248]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r11,lpe36efc9ef6r154,lpe36efc9ef6r155,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r160,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r163,lpe36efc9ef6r164,lpe36efc9ef6r166,lpe36efc9ef6r167],[1,809583557,7481574605,80,4451772814,798098997,1175661408,7726619810,12357516390,7726619730,12273378770,-6762262132,1394503728,10,1377784248]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r157,lpe36efc9ef6r169,lpe36efc9ef6r170,lpe36efc9ef6r171,lpe36efc9ef6r172,lpe36efc9ef6r173,lpe36efc9ef6r174,lpe36efc9ef6r175,lpe36efc9ef6r176],[2,1619167114,2789007456,64224939690,8903545628,20,1596197994,2351322816,12374233372,23091393076,64715029780,1455365424,40168272080,12797626419,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r157,lpe36efc9ef6r169,lpe36efc9ef6r170,lpe36efc9ef6r171,lpe36efc9ef6r172,lpe36efc9ef6r173,lpe36efc9ef6r174,lpe36efc9ef6r175,lpe36efc9ef6r166,lpe36efc9ef6r167],[2,1619167114,2789007456,64224939690,8903545628,1596197994,2351322816,12374233372,23091393076,64715029780,1455365424,40168272080,12797626419,20,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r157,lpe36efc9ef6r169,lpe36efc9ef6r170,lpe36efc9ef6r171,lpe36efc9ef6r172,lpe36efc9ef6r173,lpe36efc9ef6r174,lpe36efc9ef6r177,lpe36efc9ef6r178],[2,1619167114,2789007456,64224939690,8903545628,20,1596197994,2351322816,12374233372,23091393076,64715029780,1455365424,40168272080,10042057923,2755568496]⟩]
private theorem lpe36efc9ef6k10:FQ.allOk 14 lpe36efc9ef6c10=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c11:List FQ.C:=[⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r180,lpe36efc9ef6r156,lpe36efc9ef6r181,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r183,lpe36efc9ef6r184,lpe36efc9ef6r185,lpe36efc9ef6r22],[31,25097090267,43229615568,485281342085,1607027418040,98374440710,64850641155,310,14713675845,264831211910,1158682450610,-182108816313,10027393062,42711311688,3664068600,138004957234]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r186,lpe36efc9ef6r187,lpe36efc9ef6r182,lpe36efc9ef6r183,lpe36efc9ef6r184,lpe36efc9ef6r185,lpe36efc9ef6r27],[1,809583557,1394503728,16734042810,4034838455,14713675845,10,8068307615,20298712290,3990494985,31879616810,-9671555583,798098997,1377784248,2016734580,10261903031]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r181,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r186,lpe36efc9ef6r187,lpe36efc9ef6r182,lpe36efc9ef6r184,lpe36efc9ef6r188],[1,809583557,1394503728,8639668910,9621531434,4451772814,10,798098997,14479165876,8866406612,8213843405,798098997,12040525815,-3286763607,1377784248,1175661408]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r181,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r186,lpe36efc9ef6r187,lpe36efc9ef6r182,lpe36efc9ef6r183,lpe36efc9ef6r166,lpe36efc9ef6r167],[1,809583557,1394503728,15399722006,7564123970,4451772814,504183645,5367789964,8572491260,16443473261,1973760405,15567510039,-5638086423,293915352,10,1377784248]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r186,lpe36efc9ef6r187,lpe36efc9ef6r182,lpe36efc9ef6r189,lpe36efc9ef6r183,lpe36efc9ef6r184],[1,809583557,1394503728,10694007986,3530654810,4451772814,10,9401259124,8572491260,12073881671,3990494985,19937101629,-6310331283,168061215,293915352,1377784248]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r186,lpe36efc9ef6r187,lpe36efc9ef6r182,lpe36efc9ef6r189,lpe36efc9ef6r183,lpe36efc9ef6r166,lpe36efc9ef6r167],[1,809583557,1394503728,10694007986,3530654810,4451772814,9401259124,8572491260,12073881671,3990494985,19937101629,-6310331283,168061215,293915352,10,1377784248]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r190,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r182,lpe36efc9ef6r189,lpe36efc9ef6r192,lpe36efc9ef6r184],[2,1619167114,2789007456,4101481916,2159516014,8903545628,20,48489728410,2351322816,8244312200,33746925734,24206292140,-22819470801,532065998,56470718380,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r190,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r191,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r182,lpe36efc9ef6r189,lpe36efc9ef6r192,lpe36efc9ef6r166,lpe36efc9ef6r167],[2,1619167114,2789007456,4101481916,2159516014,8903545628,48489728410,2351322816,8244312200,33746925734,24206292140,-22819470801,532065998,56470718380,20,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r194,lpe36efc9ef6r195,lpe36efc9ef6r184,lpe36efc9ef6r196],[2,1619167114,2789007456,1904207701,29295511052,38912225876,8903545628,20,20084136040,62628742496,-11362121196,17732813224,4901977912,798098997,2755568496,17784945794]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r169,lpe36efc9ef6r172,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r184,lpe36efc9ef6r197],[2,1619167114,2789007456,65407564184,66688368494,8244312200,8903545628,20,7980989970,20084136040,17784945794,72432698320,-11362121196,17732813224,2755568496,798098997]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r199,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r184,lpe36efc9ef6r200],[2,1619167114,2789007456,18802428674,17784945794,23942970710,8903545628,20,7980989970,263321430,20084136040,40508738440,-11362121196,17732813224,2755568496,798098997]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r194,lpe36efc9ef6r184,lpe36efc9ef6r201],[2,1619167114,2789007456,23679648480,34764408614,17784945794,12234807185,8903545628,20,20084136040,48489728410,-11362121196,17732813224,11971484955,2755568496,798098997]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r184,lpe36efc9ef6r202],[4,3238334228,5578014912,4794017120,37604857348,35569891588,48412584280,17807091256,40,10641319960,40168272080,81017476880,-22724242392,35465626448,5511136992,266032999]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r184,lpe36efc9ef6r203],[8,6476668456,11156029824,30870674160,117774994536,71139783176,96825168560,35614182512,80,10641319960,80336544160,183317593680,-45448484784,70931252896,11022273984,266032999]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r191,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r195,lpe36efc9ef6r166,lpe36efc9ef6r167],[2,1619167114,2789007456,11708163525,66688368494,17784945794,8244312200,8903545628,7980989970,20084136040,72432698320,-11362121196,17732813224,798098997,20,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r187,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r204,lpe36efc9ef6r184,lpe36efc9ef6r196,lpe36efc9ef6r205],[10,8095835570,13945037280,48452338910,219071018940,44517728140,100,100420680200,227649990070,36473943290,-56810605980,88664066120,1225494478,13777842480,64414839410,2765000507]⟩]
private theorem lpe36efc9ef6k11:FQ.allOk 15 lpe36efc9ef6c11=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c12:List FQ.C:=[⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r204,lpe36efc9ef6r184,lpe36efc9ef6r206,lpe36efc9ef6r196,lpe36efc9ef6r207],[10,8095835570,13945037280,227894957160,44517728140,100,53944608280,46476071920,153523913080,-56810605980,42187994200,1225494478,13777842480,34497676300,64414839410,2765000507]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r204,lpe36efc9ef6r184,lpe36efc9ef6r206,lpe36efc9ef6r196,lpe36efc9ef6r208],[20,16191671140,27890074560,400489904180,89035456280,200,107889216560,92952143840,307047826160,-113621211960,84375988400,5215989463,27555684960,82820355135,73529668680,2765000507]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r204,lpe36efc9ef6r184,lpe36efc9ef6r206,lpe36efc9ef6r196,lpe36efc9ef6r209],[130,105245862410,181285484640,2796734412660,578730465820,1300,590679887360,714788955240,1885210849760,-738537877740,437843904320,18696428721,179111952240,406994784295,782092902190,5530001014]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r204,lpe36efc9ef6r184,lpe36efc9ef6r206,lpe36efc9ef6r196,lpe36efc9ef6r210],[140,113341697980,195230521920,3079929379960,623248193960,1400,755224515920,650665006880,2149334783120,-795348483720,590631918800,22686923706,192889794720,510617473270,791207731460,2765000507]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r184,lpe36efc9ef6r197],[2,1619167114,2789007456,47622618390,66688368494,17784945794,8244312200,8903545628,20,7980989970,20084136040,72432698320,-11362121196,17732813224,2755568496,798098997]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r184,lpe36efc9ef6r206,lpe36efc9ef6r211,lpe36efc9ef6r200],[100,80958355700,139450372800,701223002960,1398338893740,445177281400,1000,587073785240,1004206802000,1649388348520,-568106059800,886640661200,137778424800,389214644980,9401214337,30503735513]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r204,lpe36efc9ef6r184,lpe36efc9ef6r206,lpe36efc9ef6r201],[4,3238334228,5578014912,21642877408,19607911648,64374564220,17807091256,40,40168272080,81017476880,-22724242392,35465626448,798098997,5511136992,4517137845,798098997]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r190,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r204,lpe36efc9ef6r184,lpe36efc9ef6r212],[2,1619167114,2789007456,11971484155,22120004056,17506107280,8903545628,20,2351322816,40168272080,40168272080,8584778560,-11362121196,798098997,2755568496,23942969910]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r190,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r191,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r204,lpe36efc9ef6r166,lpe36efc9ef6r167],[2,1619167114,2789007456,10148518301,19329073134,8903545628,23942969910,2351322816,40168272080,1822965854,40168272080,8584778560,-11362121196,798098997,20,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r172,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r194,lpe36efc9ef6r213,lpe36efc9ef6r184],[2,1619167114,2789007456,34764408614,5550139409,12234807185,8903545628,20,20084136040,12234806385,48489728410,-11362121196,17732813224,11971484955,798098997,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r169,lpe36efc9ef6r172,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r194,lpe36efc9ef6r213,lpe36efc9ef6r166,lpe36efc9ef6r167],[2,1619167114,2789007456,34764408614,5550139409,12234807185,8903545628,20084136040,12234806385,48489728410,-11362121196,17732813224,11971484955,798098997,20,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r214,lpe36efc9ef6r184,lpe36efc9ef6r205,lpe36efc9ef6r196],[10,8095835570,13945037280,137009797515,109712720920,219071018940,44517728140,100,100420680200,288633822920,-56810605980,88664066120,612747239,13777842480,3377747746,82797256580]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r169,lpe36efc9ef6r172,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r184,lpe36efc9ef6r200],[2,1619167114,2789007456,17521624364,18802428674,24206292140,8903545628,20,7980989970,20084136040,17784945794,40508738440,-11362121196,17732813224,2755568496,798098997]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r172,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r214,lpe36efc9ef6r184,lpe36efc9ef6r201],[22,17810838254,30679082016,300481232599,310579585024,266269213540,97939001908,220,220925496440,171691433824,509444042600,-124983333156,195060945464,2394296991,30311253456,6384791976]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r169,lpe36efc9ef6r172,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r184,lpe36efc9ef6r202],[4,3238334228,5578014912,40363908708,37604857348,48412584280,17807091256,40,10641319960,40168272080,35569891588,81017476880,-22724242392,35465626448,5511136992,266032999]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r184,lpe36efc9ef6r203],[8,6476668456,11156029824,198835625896,311425331656,35614182512,80,10641319960,9405291264,32977248800,71139783176,96825168560,183317593680,-45448484784,11022273984,266032999]⟩]
private theorem lpe36efc9ef6k12:FQ.allOk 15 lpe36efc9ef6c12=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c13:List FQ.C:=[⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r199,lpe36efc9ef6r169,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r184,lpe36efc9ef6r215,lpe36efc9ef6r207,lpe36efc9ef6r196],[10,8095835570,13945037280,224034642810,44517728140,100,3860314350,53944608280,46476071920,153523913080,-56810605980,42187994200,13777842480,1225494478,2765000507,64414839410]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r169,lpe36efc9ef6r172,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r184,lpe36efc9ef6r200],[2,1619167114,2789007456,18802428674,17521624364,24206292140,8903545628,20,7980989970,20084136040,263321430,40508738440,-11362121196,17732813224,2755568496,798098997]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r214,lpe36efc9ef6r184,lpe36efc9ef6r201],[22,17810838254,30679082016,128789798775,310579585024,171691433824,266269213540,97939001908,220,220925496440,509444042600,-124983333156,195060945464,2394296991,30311253456,6384791976]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r187,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r214,lpe36efc9ef6r184,lpe36efc9ef6r208],[22,17810838254,30679082016,52999987474,171691433824,266269213540,97939001908,220,220925496440,380654243825,128789798775,-124983333156,195060945464,2394296991,30311253456,6384791976]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r199,lpe36efc9ef6r169,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r214,lpe36efc9ef6r184,lpe36efc9ef6r209,lpe36efc9ef6r196],[250,202395889250,348625932000,5372274016805,1112943203500,2500,293698757095,1078395387320,1432121617680,3567878007320,-1420265149500,784480035320,18696428721,344446062000,13510990984,2036153937040]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r187,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r214,lpe36efc9ef6r184,lpe36efc9ef6r201],[22,17810838254,30679082016,52999987474,171691433824,266269213540,97939001908,220,220925496440,380654243825,128789798775,-124983333156,195060945464,2394296991,30311253456,6384791976]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r187,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r184,lpe36efc9ef6r202],[4,3238334228,5578014912,28016823108,35569891588,48412584280,17807091256,40,10641319960,40168272080,76223459760,4794017120,-22724242392,35465626448,5511136992,266032999]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r199,lpe36efc9ef6r169,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r214,lpe36efc9ef6r184,lpe36efc9ef6r210,lpe36efc9ef6r196],[130,105245862410,181285484640,2855733047265,578730465820,1300,198660723035,701279907640,604188934960,1995810870040,-738537877740,548443924600,11343461853,179111952240,3377747746,1042586858080]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r169,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r184,lpe36efc9ef6r197],[2,1619167114,2789007456,73651876384,83176992894,8903545628,20,7980989970,11839823840,17784945794,8244312200,72432698320,-11362121196,9488501024,2755568496,798098997]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r190,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r191,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r182,lpe36efc9ef6r189,lpe36efc9ef6r214,lpe36efc9ef6r166,lpe36efc9ef6r167],[30,24287506710,41835111840,79797289355,221725492500,133553184420,642639848580,35269842240,123664683000,473811145800,363094382100,-158762227280,2333918132,8470607757,300,41333527440]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r216,lpe36efc9ef6r184,lpe36efc9ef6r205,lpe36efc9ef6r196],[30,24287506710,41835111840,358945877230,292373328420,706232835940,133553184420,300,301262040600,841391579200,-170431817940,265992198360,2450988956,41333527440,9520495999,266774186910]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r172,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r216,lpe36efc9ef6r184,lpe36efc9ef6r201],[20,16191671140,27890074560,306902578145,347644086140,242062921400,89035456280,200,200841360400,177849457940,484897284100,-113621211960,177328132240,2394296991,27555684960,5586692979]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r199,lpe36efc9ef6r169,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r216,lpe36efc9ef6r184,lpe36efc9ef6r207,lpe36efc9ef6r196],[30,24287506710,41835111840,684358873210,133553184420,300,72855666950,161833824840,139428215760,460571739240,-170431817940,126563982600,2450988956,41333527440,9520495999,266774186910]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r216,lpe36efc9ef6r184,lpe36efc9ef6r201],[20,16191671140,27890074560,129053120205,347644086140,177849457940,242062921400,89035456280,200,200841360400,484897284100,-113621211960,177328132240,2394296991,27555684960,5586692979]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r216,lpe36efc9ef6r184,lpe36efc9ef6r208],[20,16191671140,27890074560,129053120205,347644086140,177849457940,242062921400,89035456280,200,200841360400,484897284100,-113621211960,177328132240,2394296991,27555684960,5586692979]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r199,lpe36efc9ef6r169,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r216,lpe36efc9ef6r184,lpe36efc9ef6r209,lpe36efc9ef6r196],[190,153820875830,264955708320,4254935397005,845836834660,1900,350346770695,834537637340,1073455286460,2726544428540,-1079401513620,611161969820,18696428721,261779007120,9520495999,1689569850430]⟩]
private theorem lpe36efc9ef6k13:FQ.allOk 15 lpe36efc9ef6c13=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c14:List FQ.C:=[⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r199,lpe36efc9ef6r169,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r182,lpe36efc9ef6r193,lpe36efc9ef6r216,lpe36efc9ef6r184,lpe36efc9ef6r210,lpe36efc9ef6r196],[400,323833422800,557801491200,9188254949460,1780709125600,4000,907938919340,2157784331200,1859042876800,6140956523200,-2272424239200,1687519768000,45373847412,551113699200,9520495999,3556989158800]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r190,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r191,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r182,lpe36efc9ef6r189,lpe36efc9ef6r216,lpe36efc9ef6r166,lpe36efc9ef6r167],[24,19430005368,33468089472,61014295565,143497962972,106842547536,581876740920,28215873792,98931746400,379048916640,290475505680,-132656853662,737720138,8470607757,240,33066821952]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r181,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r186,lpe36efc9ef6r187,lpe36efc9ef6r217,lpe36efc9ef6r183,lpe36efc9ef6r218],[1,809583557,1394503728,15399722006,7564123970,4451772814,10,504183645,5367789964,8572491260,16443473261,1973760405,15567510039,-5638086423,293915352,1377784248]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r186,lpe36efc9ef6r187,lpe36efc9ef6r217,lpe36efc9ef6r189,lpe36efc9ef6r183,lpe36efc9ef6r218],[1,809583557,1394503728,10694007986,3530654810,4451772814,10,9401259124,8572491260,12073881671,3990494985,19937101629,-6310331283,168061215,293915352,1377784248]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r190,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r217,lpe36efc9ef6r189,lpe36efc9ef6r192,lpe36efc9ef6r218],[2,1619167114,2789007456,4101481916,2159516014,8903545628,20,48489728410,2351322816,8244312200,33746925734,24206292140,-22819470801,532065998,56470718380,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r217,lpe36efc9ef6r193,lpe36efc9ef6r195,lpe36efc9ef6r218],[2,1619167114,2789007456,11708163525,66688368494,17784945794,8244312200,8903545628,20,7980989970,20084136040,72432698320,-11362121196,17732813224,798098997,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r190,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r217,lpe36efc9ef6r204,lpe36efc9ef6r218],[2,1619167114,2789007456,10148518301,19329073134,8903545628,20,23942969910,2351322816,40168272080,1822965854,40168272080,8584778560,-11362121196,798098997,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r172,lpe36efc9ef6r162,lpe36efc9ef6r217,lpe36efc9ef6r193,lpe36efc9ef6r194,lpe36efc9ef6r213,lpe36efc9ef6r218],[2,1619167114,2789007456,34764408614,5550139409,12234807185,8903545628,20,20084136040,12234806385,48489728410,-11362121196,17732813224,11971484955,798098997,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r190,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r217,lpe36efc9ef6r189,lpe36efc9ef6r214,lpe36efc9ef6r218],[30,24287506710,41835111840,79797289355,221725492500,133553184420,300,642639848580,35269842240,123664683000,473811145800,363094382100,-158762227280,2333918132,8470607757,41333527440]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r190,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r217,lpe36efc9ef6r189,lpe36efc9ef6r216,lpe36efc9ef6r218],[24,19430005368,33468089472,61014295565,143497962972,106842547536,240,581876740920,28215873792,98931746400,379048916640,290475505680,-132656853662,737720138,8470607757,33066821952]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r181,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r186,lpe36efc9ef6r187,lpe36efc9ef6r219,lpe36efc9ef6r183,lpe36efc9ef6r218],[1,809583557,1394503728,15399722006,7564123970,4451772814,10,504183645,5367789964,8572491260,16443473261,1973760405,15567510039,5638086423,293915352,1377784248]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r186,lpe36efc9ef6r187,lpe36efc9ef6r219,lpe36efc9ef6r189,lpe36efc9ef6r183,lpe36efc9ef6r218],[1,809583557,1394503728,10694007986,3530654810,4451772814,10,9401259124,8572491260,12073881671,3990494985,19937101629,6310331283,168061215,293915352,1377784248]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r190,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r219,lpe36efc9ef6r189,lpe36efc9ef6r192,lpe36efc9ef6r218],[2,1619167114,2789007456,4101481916,2159516014,8903545628,20,48489728410,2351322816,8244312200,33746925734,24206292140,22819470801,532065998,56470718380,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r169,lpe36efc9ef6r162,lpe36efc9ef6r219,lpe36efc9ef6r193,lpe36efc9ef6r195,lpe36efc9ef6r218],[2,1619167114,2789007456,11708163525,66688368494,17784945794,8244312200,8903545628,20,7980989970,20084136040,72432698320,11362121196,17732813224,798098997,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r190,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r162,lpe36efc9ef6r219,lpe36efc9ef6r204,lpe36efc9ef6r218],[2,1619167114,2789007456,10148518301,19329073134,8903545628,20,23942969910,2351322816,40168272080,1822965854,40168272080,8584778560,11362121196,798098997,2755568496]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r102,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r169,lpe36efc9ef6r172,lpe36efc9ef6r162,lpe36efc9ef6r219,lpe36efc9ef6r193,lpe36efc9ef6r194,lpe36efc9ef6r213,lpe36efc9ef6r218],[2,1619167114,2789007456,34764408614,5550139409,12234807185,8903545628,20,20084136040,12234806385,48489728410,11362121196,17732813224,11971484955,798098997,2755568496]⟩]
private theorem lpe36efc9ef6k14:FQ.allOk 15 lpe36efc9ef6c14=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c15:List FQ.C:=[⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r190,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r219,lpe36efc9ef6r189,lpe36efc9ef6r214,lpe36efc9ef6r218],[30,24287506710,41835111840,79797289355,221725492500,133553184420,300,642639848580,35269842240,123664683000,473811145800,363094382100,158762227280,2333918132,8470607757,41333527440]⟩,⟨[lpe36efc9ef6r152,lpe36efc9ef6r153,lpe36efc9ef6r168,lpe36efc9ef6r190,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r156,lpe36efc9ef6r191,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r172,lpe36efc9ef6r161,lpe36efc9ef6r219,lpe36efc9ef6r189,lpe36efc9ef6r216,lpe36efc9ef6r218],[24,19430005368,33468089472,61014295565,143497962972,106842547536,240,581876740920,28215873792,98931746400,379048916640,290475505680,132656853662,737720138,8470607757,33066821952]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r170,lpe36efc9ef6r223,lpe36efc9ef6r166,lpe36efc9ef6r224,lpe36efc9ef6r182,lpe36efc9ef6r225,lpe36efc9ef6r226],[3,4183511184,8160,1081939192,12273379250,30,2394296991,3526984224,9918922585,70171330705,2428750671,105946164805,735143295,1064992786,72525787370,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r170,lpe36efc9ef6r224,lpe36efc9ef6r182,lpe36efc9ef6r225,lpe36efc9ef6r227,lpe36efc9ef6r228,lpe36efc9ef6r226],[3,4183511184,8160,1081939192,12273379250,30,2394296991,3526984224,9918922585,70171330705,735143295,1064992786,72525787370,105946164805,-2428750671,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r170,lpe36efc9ef6r224,lpe36efc9ef6r182,lpe36efc9ef6r225,lpe36efc9ef6r229,lpe36efc9ef6r230,lpe36efc9ef6r226],[3,4183511184,8160,1081939192,12273379250,30,2394296991,3526984224,9918922585,70171330705,735143295,1064992786,72525787370,-105136581248,809583557,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r170,lpe36efc9ef6r224,lpe36efc9ef6r182,lpe36efc9ef6r225,lpe36efc9ef6r231,lpe36efc9ef6r232,lpe36efc9ef6r226],[3,4183511184,8160,1081939192,12273379250,30,2394296991,3526984224,9918922585,70171330705,735143295,1064992786,72525787370,103517414134,2428750671,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r169,lpe36efc9ef6r170,lpe36efc9ef6r223,lpe36efc9ef6r166,lpe36efc9ef6r224,lpe36efc9ef6r233,lpe36efc9ef6r234,lpe36efc9ef6r217,lpe36efc9ef6r165,lpe36efc9ef6r226],[3,89498686563,1081939192,12273379250,30,2394296991,3526984224,53198439672,2428750671,16447486402,17708034328,55552896337,16972891033,1064992786,4183511184,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r235,lpe36efc9ef6r236,lpe36efc9ef6r237,lpe36efc9ef6r238,lpe36efc9ef6r239,lpe36efc9ef6r240],[3,2428750671,735143295,34718101865,1081939192,12273379250,30,2394296991,3526984224,13892692620,37072550370,4259971144,35453237000,41534160606,4183511184,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r238,lpe36efc9ef6r241,lpe36efc9ef6r242,lpe36efc9ef6r92,lpe36efc9ef6r243,lpe36efc9ef6r244],[3,2428750671,4183511184,73260930665,71790652235,1081939192,12273379250,30,2394296991,3526984224,41534160606,1064992786,4133352744,70906474000,60252408120,72525787370]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r224,lpe36efc9ef6r238,lpe36efc9ef6r245,lpe36efc9ef6r246,lpe36efc9ef6r247,lpe36efc9ef6r243,lpe36efc9ef6r248],[3,2428750671,4183511184,2354456665,142697126235,1081939192,12273379250,30,2394296991,70906474000,41534160606,1064992786,4133352744,72525787370,53198439672,3526984224]⟩]
private theorem lpe36efc9ef6k15:FQ.allOk 15 lpe36efc9ef6c15=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c16:List FQ.C:=[⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r11,lpe36efc9ef6r198,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r249,lpe36efc9ef6r170,lpe36efc9ef6r250,lpe36efc9ef6r171,lpe36efc9ef6r223,lpe36efc9ef6r166,lpe36efc9ef6r224,lpe36efc9ef6r225,lpe36efc9ef6r251],[2,2789007456,63888137905,63888516151,8903545628,20,1596187897,2351322816,10097,15621362125,10097,24546879664,1619167114,54266190094,490105627,40168231692,2755568496]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r169,lpe36efc9ef6r250,lpe36efc9ef6r223,lpe36efc9ef6r166,lpe36efc9ef6r253,lpe36efc9ef6r254,lpe36efc9ef6r251],[3,4183511184,735143295,29357119005,4846969120,25782659198,13423218282,26778536724,30,2394296991,3526984224,17732813224,2428750671,47925534909,4184218779,43515472422,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r250,lpe36efc9ef6r223,lpe36efc9ef6r166,lpe36efc9ef6r182,lpe36efc9ef6r254,lpe36efc9ef6r226],[3,4183511184,735143295,29357119005,7198291936,23431336382,13423218282,26778536724,30,2394296991,3526984224,20084136040,2428750671,47925534909,8317571523,43515472422,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r250,lpe36efc9ef6r182,lpe36efc9ef6r254,lpe36efc9ef6r227,lpe36efc9ef6r228,lpe36efc9ef6r226],[3,4183511184,735143295,29357119005,7198291936,23431336382,13423218282,26778536724,30,2394296991,3526984224,20084136040,8317571523,43515472422,47925534909,-2428750671,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r250,lpe36efc9ef6r182,lpe36efc9ef6r254,lpe36efc9ef6r229,lpe36efc9ef6r230,lpe36efc9ef6r226],[3,4183511184,735143295,29357119005,7198291936,23431336382,13423218282,26778536724,30,2394296991,3526984224,20084136040,8317571523,43515472422,-47115951352,809583557,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r250,lpe36efc9ef6r182,lpe36efc9ef6r254,lpe36efc9ef6r231,lpe36efc9ef6r232,lpe36efc9ef6r226],[3,4183511184,735143295,29357119005,7198291936,23431336382,13423218282,26778536724,30,2394296991,3526984224,20084136040,8317571523,43515472422,45496784238,2428750671,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r11,lpe36efc9ef6r198,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r158,lpe36efc9ef6r249,lpe36efc9ef6r170,lpe36efc9ef6r250,lpe36efc9ef6r223,lpe36efc9ef6r224,lpe36efc9ef6r233,lpe36efc9ef6r234,lpe36efc9ef6r255,lpe36efc9ef6r219,lpe36efc9ef6r226],[1,1394503728,28883460292,16612308785,4451772814,10,1175661408,798098997,17689839049,798098997,809583557,4899750169,13035136645,3856603407,21850567214,3286763607,1377784248]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r11,lpe36efc9ef6r198,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r158,lpe36efc9ef6r249,lpe36efc9ef6r170,lpe36efc9ef6r250,lpe36efc9ef6r223,lpe36efc9ef6r224,lpe36efc9ef6r233,lpe36efc9ef6r234,lpe36efc9ef6r255,lpe36efc9ef6r256,lpe36efc9ef6r226],[1,1394503728,28883460292,16612308785,4451772814,10,1175661408,798098997,17689839049,798098997,809583557,4899750169,13035136645,3856603407,21850567214,3286763607,1377784248]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r11,lpe36efc9ef6r198,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r158,lpe36efc9ef6r249,lpe36efc9ef6r170,lpe36efc9ef6r250,lpe36efc9ef6r223,lpe36efc9ef6r224,lpe36efc9ef6r233,lpe36efc9ef6r234,lpe36efc9ef6r255,lpe36efc9ef6r257,lpe36efc9ef6r226],[1,1394503728,28883460292,16612308785,4451772814,10,1175661408,798098997,17689839049,798098997,809583557,4899750169,13035136645,3856603407,21850567214,3286763607,1377784248]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r170,lpe36efc9ef6r166,lpe36efc9ef6r224,lpe36efc9ef6r236,lpe36efc9ef6r165,lpe36efc9ef6r258,lpe36efc9ef6r259,lpe36efc9ef6r242],[3,2428750671,8160,1081939192,12273379250,30,2394296991,3526984224,9918922585,70171330705,103517414134,735143295,4259971144,4183511184,36262893685,36262893685,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r170,lpe36efc9ef6r166,lpe36efc9ef6r224,lpe36efc9ef6r236,lpe36efc9ef6r260,lpe36efc9ef6r258,lpe36efc9ef6r261,lpe36efc9ef6r246],[3,2428750671,8160,1081939192,12273379250,30,2394296991,3526984224,9918922585,70171330705,103517414134,735143295,4259971144,4183511184,36262893685,36262893685,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r170,lpe36efc9ef6r224,lpe36efc9ef6r236,lpe36efc9ef6r238,lpe36efc9ef6r260,lpe36efc9ef6r258,lpe36efc9ef6r262,lpe36efc9ef6r246],[3,2428750671,8160,1081939192,12273379250,30,2394296991,3526984224,9918922585,70171330705,735143295,4259971144,41534160606,4183511184,36262893685,36262893685,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r169,lpe36efc9ef6r170,lpe36efc9ef6r235,lpe36efc9ef6r223,lpe36efc9ef6r224,lpe36efc9ef6r263,lpe36efc9ef6r237,lpe36efc9ef6r264,lpe36efc9ef6r227,lpe36efc9ef6r265,lpe36efc9ef6r258],[12,103703689437,12847699056,40573574712,120,9577187964,14107936896,56238124650,78277817019,9715002684,2940573180,8519942288,112223599085,16734044736,42781827012,16533410976,49800866688]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r250,lpe36efc9ef6r166,lpe36efc9ef6r224,lpe36efc9ef6r266,lpe36efc9ef6r267,lpe36efc9ef6r217,lpe36efc9ef6r165,lpe36efc9ef6r226],[3,2428750671,48056451631,28446713432,23453972382,36809290824,30,2394296991,3526984224,20084136040,55527538338,735143295,25076885250,-48530849472,13332948573,4183511184,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r11,lpe36efc9ef6r44,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r268,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r241,lpe36efc9ef6r242,lpe36efc9ef6r269,lpe36efc9ef6r92,lpe36efc9ef6r243,lpe36efc9ef6r270],[2,1619167114,2789007456,24034969118,15643212872,20,1596197994,2351322816,12273379250,-12273379250,3142681904,2755558399,2755568496,40658367610,30906477000,40168272080,12763474780]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r271,lpe36efc9ef6r166,lpe36efc9ef6r267,lpe36efc9ef6r241,lpe36efc9ef6r242,lpe36efc9ef6r92,lpe36efc9ef6r272,lpe36efc9ef6r273],[1,809583557,1394503728,245047765,9785706335,4474406094,8926178908,10,798098997,20084136040,15165594746,-14505157474,2772523841,1377784248,4295281368,1175661408,14505157474]⟩]
private theorem lpe36efc9ef6k16:FQ.allOk 16 lpe36efc9ef6c16=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c17:List FQ.C:=[⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r158,lpe36efc9ef6r249,lpe36efc9ef6r224,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r241,lpe36efc9ef6r242,lpe36efc9ef6r274,lpe36efc9ef6r275,lpe36efc9ef6r243,lpe36efc9ef6r244],[1,809583557,1394503728,69007422580,4451772814,10,1175661408,798098997,61636021242,21850567214,57545854630,-3286763607,1377784248,-21636024242,21052468217,20084136040,60592874480]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r250,lpe36efc9ef6r166,lpe36efc9ef6r267,lpe36efc9ef6r276,lpe36efc9ef6r165,lpe36efc9ef6r277],[3,2428750671,735143295,29357119005,7198291936,23431336382,13423218282,26778536724,30,2394296991,3526984224,20084136040,45496784238,-43515472422,8317571523,4183511184,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r198,lpe36efc9ef6r252,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r169,lpe36efc9ef6r250,lpe36efc9ef6r166,lpe36efc9ef6r224,lpe36efc9ef6r267,lpe36efc9ef6r245,lpe36efc9ef6r246,lpe36efc9ef6r278,lpe36efc9ef6r279],[6,4857501342,8367022368,203064068962,24786781672,26710636884,60,4788593982,7053968448,35465626448,37436495028,1470286590,-60252408120,23329777227,8266705488,133892683620,397209177022]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r224,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r245,lpe36efc9ef6r246,lpe36efc9ef6r247,lpe36efc9ef6r243,lpe36efc9ef6r280],[1,809583557,1394503728,4875945305,72112467245,4451772814,10,798098997,1175661408,39999997000,12273379250,38391478702,-1690565613,1377784248,44630894540,20084136040,12273379250]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r11,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r170,lpe36efc9ef6r166,lpe36efc9ef6r224,lpe36efc9ef6r267,lpe36efc9ef6r245,lpe36efc9ef6r246,lpe36efc9ef6r243,lpe36efc9ef6r281],[1,809583557,1394503728,10030754100,4474406094,8926178908,10,798098997,1175661408,4050233603,15165594746,245047765,-14505157474,2772523841,1377784248,16033902437,14505157474]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r190,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r158,lpe36efc9ef6r249,lpe36efc9ef6r166,lpe36efc9ef6r267,lpe36efc9ef6r245,lpe36efc9ef6r246,lpe36efc9ef6r243,lpe36efc9ef6r282],[2,1619167114,2789007456,303978835896,249652783892,18458588130,107153142990,116056688618,20,2351322816,1596197994,275183293028,-151436366716,51454817095,2755568496,40168272080,153032564710]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r271,lpe36efc9ef6r170,lpe36efc9ef6r166,lpe36efc9ef6r267,lpe36efc9ef6r245,lpe36efc9ef6r246,lpe36efc9ef6r272,lpe36efc9ef6r273],[1,809583557,1394503728,245047765,9785706335,4474406094,8926178908,10,798098997,15788854672,4295281368,15165594746,-14505157474,2772523841,1377784248,1175661408,14505157474]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r165,lpe36efc9ef6r283,lpe36efc9ef6r284,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r286,lpe36efc9ef6r287,lpe36efc9ef6r140,lpe36efc9ef6r243,lpe36efc9ef6r288],[1,809583557,70421222101,4451772814,10,60159319070,134163358342,1394503728,798098997,-9671555583,1377784248,39999997000,4235542750,2016734580,128676336990,16136615230,56168824085]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r283,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r286,lpe36efc9ef6r287,lpe36efc9ef6r140,lpe36efc9ef6r243,lpe36efc9ef6r290],[3,2428750671,13355318442,30,70421222101,180477957210,120805186622,-29014666749,4183511184,2394296991,4133352744,119999991000,83127850351,6050203740,33922900465,48409845690,42757194048]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r164,lpe36efc9ef6r249,lpe36efc9ef6r224,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r283,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r140,lpe36efc9ef6r243,lpe36efc9ef6r291,lpe36efc9ef6r22,lpe36efc9ef6r279],[4,3238334228,40,2016734580,8875232680,7895041620,71168964048,11432398013,5578014912,1175661408,5511136992,151124755320,64546460920,68579930080,135938974820,17807091256,149045180520]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r249,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r283,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r286,lpe36efc9ef6r140,lpe36efc9ef6r243,lpe36efc9ef6r291,lpe36efc9ef6r27],[4,3238334228,140169947840,40,2016734580,7895041620,71168964048,11432398013,5578014912,1175661408,5511136992,159999988000,8875232680,73421693600,68579930080,135938974820,122362856584]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r164,lpe36efc9ef6r224,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r292,lpe36efc9ef6r293,lpe36efc9ef6r140,lpe36efc9ef6r243,lpe36efc9ef6r22,lpe36efc9ef6r279],[3,2428750671,30,13008522545,12273379250,36820137750,66080919106,-5071696839,4183511184,4133352744,106991468455,3526984224,2394296991,60252408120,53198439672,13355318442,85881113972]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r164,lpe36efc9ef6r249,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r286,lpe36efc9ef6r292,lpe36efc9ef6r140,lpe36efc9ef6r243,lpe36efc9ef6r22,lpe36efc9ef6r1],[3,2428750671,30,2394296991,21052468217,65551701642,88427691022,-9860290821,4183511184,4133352744,119999991000,24181908503,3526984224,79645722641,53198439672,13355318442,27687882195]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r164,lpe36efc9ef6r224,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r292,lpe36efc9ef6r140,lpe36efc9ef6r243,lpe36efc9ef6r294,lpe36efc9ef6r22,lpe36efc9ef6r279],[3,2428750671,30,13008522545,12273379250,36820137750,66080919106,-5071696839,4183511184,4133352744,106991468455,3526984224,60252408120,53198439672,2394296991,13355318442,85881113972]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r286,lpe36efc9ef6r292,lpe36efc9ef6r140,lpe36efc9ef6r243,lpe36efc9ef6r294,lpe36efc9ef6r27],[3,2428750671,72872591427,30,12273379250,36820137750,66080919106,-5071696839,4183511184,4133352744,119999991000,13008522545,3526984224,73260930665,53198439672,2394296991,59517272985]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r164,lpe36efc9ef6r249,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r286,lpe36efc9ef6r140,lpe36efc9ef6r243,lpe36efc9ef6r295,lpe36efc9ef6r22,lpe36efc9ef6r1],[3,2428750671,30,2394296991,21052468217,65551701642,88427691022,-9860290821,4183511184,4133352744,119999991000,24181908503,79645722641,60252408120,3526984224,13355318442,27687882195]⟩]
private theorem lpe36efc9ef6k17:FQ.allOk 16 lpe36efc9ef6c17=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c18:List FQ.C:=[⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r164,lpe36efc9ef6r224,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r293,lpe36efc9ef6r140,lpe36efc9ef6r243,lpe36efc9ef6r295,lpe36efc9ef6r22,lpe36efc9ef6r279],[3,2428750671,30,13008522545,12273379250,36820137750,66080919106,-5071696839,4183511184,4133352744,106991468455,2394296991,60252408120,60252408120,3526984224,13355318442,85881113972]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r283,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r286,lpe36efc9ef6r293,lpe36efc9ef6r140,lpe36efc9ef6r243,lpe36efc9ef6r27,lpe36efc9ef6r291],[2,1619167114,101344359910,20,2939153520,33567747444,4959923539,2789007456,587830704,2755568496,79999994000,3429249050,1008367290,37719214090,34289965040,92440814282,56877447220]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r249,lpe36efc9ef6r224,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r283,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r243,lpe36efc9ef6r296,lpe36efc9ef6r297,lpe36efc9ef6r298],[406,328690924142,1807419762484,4060,1388034390220,4176569008710,4077079616120,13775115634252,3617188067087,566168513568,537809045180,559380404688,12063429773290,2776068780440,1601815242618,1673917649072,49830867752820]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r249,lpe36efc9ef6r224,lpe36efc9ef6r267,lpe36efc9ef6r299,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r283,lpe36efc9ef6r285,lpe36efc9ef6r300,lpe36efc9ef6r243,lpe36efc9ef6r301],[1,809583557,51774632719,4451772814,10,504183645,91774629719,1973760405,24473068773,115684516104,-27733236463,1394503728,293915352,1377784248,40609684003,17144982520,88380600160]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r249,lpe36efc9ef6r224,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r283,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r300,lpe36efc9ef6r243,lpe36efc9ef6r296,lpe36efc9ef6r298],[64,51813347648,284913460096,640,130160028372,1076854822508,224212941012,1334487974952,256337574527,89248238592,18810582528,88178191872,1483144985492,836958824536,1097278881280,97892275092,3251838623132]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r224,lpe36efc9ef6r267,lpe36efc9ef6r299,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r283,lpe36efc9ef6r285,lpe36efc9ef6r300,lpe36efc9ef6r243,lpe36efc9ef6r302,lpe36efc9ef6r301],[4,3238334228,305918525296,17807091256,40,465918513296,5878307040,130160028372,587775608376,-152780188387,5578014912,1175661408,5511136992,198739958452,68579930080,2016734580,537045247420]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r249,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r283,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r300,lpe36efc9ef6r243,lpe36efc9ef6r298],[4,3238334228,73421693600,122362856584,17807091256,40,2016734580,7895041620,71168964048,11432398013,5578014912,1175661408,5511136992,159999988000,64546460920,68579930080,135938974820]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r249,lpe36efc9ef6r271,lpe36efc9ef6r224,lpe36efc9ef6r267,lpe36efc9ef6r299,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r283,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r301,lpe36efc9ef6r303],[12,9715002684,53421273768,120,6050203740,205739790240,289101876568,23685124860,131238089264,738459249200,-129750417541,16734044736,3526984224,16533410976,190898087432,248373521860,324877472024]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r249,lpe36efc9ef6r271,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r283,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r273,lpe36efc9ef6r298],[1,809583557,2218808170,30590714146,4451772814,10,504183645,17144982520,-6094547210,1655625782,4875176407,1394503728,293915352,1377784248,39999997000,8068307615,42053051320]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r193,lpe36efc9ef6r304,lpe36efc9ef6r285,lpe36efc9ef6r140,lpe36efc9ef6r92,lpe36efc9ef6r286,lpe36efc9ef6r305,lpe36efc9ef6r301],[4,3238334228,17807091256,40,40168272080,64224940490,183828761788,-26601353447,5578014912,35465626448,64224940490,5511136992,273991556690,95775047510,129430072040,3192395988,79356363980]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r190,lpe36efc9ef6r252,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r238,lpe36efc9ef6r165,lpe36efc9ef6r193,lpe36efc9ef6r306,lpe36efc9ef6r284,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r307,lpe36efc9ef6r286,lpe36efc9ef6r298],[42,34002509394,430673089990,321124702450,186974458188,420,421766856840,581478248484,58569156576,372389077704,32112470245,57866726379,57866938416,1679999874000,30704782616,440965096120,1799980738300]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r193,lpe36efc9ef6r308,lpe36efc9ef6r306,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r300],[2,1619167114,24696387670,30704782616,8903545628,20,20084136040,32225854175,92141148754,-11362121196,2789007456,17732813224,24244864205,798098997,2755568496,79999994000,48451156345]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r193,lpe36efc9ef6r304,lpe36efc9ef6r306,lpe36efc9ef6r285,lpe36efc9ef6r140,lpe36efc9ef6r92,lpe36efc9ef6r309,lpe36efc9ef6r286],[72,58290016104,320527642608,720,723028897440,937818927875,2872457710294,-320111634086,100404268416,638381276064,739428017925,19839090995,99200465856,3285203467835,2140571766075,17784945794,1496499474930]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r193,lpe36efc9ef6r308,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r309,lpe36efc9ef6r300],[1,809583557,20329183805,32112470245,4451772814,10,10042068020,6136689625,26118099452,-1690565613,1394503728,8866406612,6136689625,1377784248,39999997000,798098997,26220825665]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r198,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r158,lpe36efc9ef6r224,lpe36efc9ef6r267,lpe36efc9ef6r310,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r306,lpe36efc9ef6r285,lpe36efc9ef6r274,lpe36efc9ef6r275,lpe36efc9ef6r243],[6,4857501342,27601114522,26710636884,60,7053968448,1470286590,48226406180,121185748960,179521133572,-34086363588,8367022368,2394296991,8266705488,-273814414952,24283436270,120504816240]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r190,lpe36efc9ef6r11,lpe36efc9ef6r252,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r193,lpe36efc9ef6r311,lpe36efc9ef6r285,lpe36efc9ef6r92,lpe36efc9ef6r22,lpe36efc9ef6r298],[4,3238334228,62867728700,143064576248,8244312200,40,40168272080,-24206292140,6966296528,19543679803,5578014912,35465626448,1596197994,5511136992,191923947880,17807091256,169071688780]⟩]
private theorem lpe36efc9ef6k18:FQ.allOk 16 lpe36efc9ef6c18=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c19:List FQ.C:=[⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r224,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r284,lpe36efc9ef6r165,lpe36efc9ef6r193,lpe36efc9ef6r312,lpe36efc9ef6r313,lpe36efc9ef6r285],[3,2428750671,18123402619,75068183751,13355318442,30,30126204060,195068174751,80375116225,216787395420,153608486546,-29014666749,4183511184,26599219836,36309438210,2394296991,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r249,lpe36efc9ef6r170,lpe36efc9ef6r250,lpe36efc9ef6r224,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r310,lpe36efc9ef6r238,lpe36efc9ef6r257,lpe36efc9ef6r283,lpe36efc9ef6r226],[27,21858756039,37651600656,128902178772,120197865978,270,13612958415,14177851125,149578892305,370119869170,310212048580,834348784370,136530826600,801656819874,152228333421,7935714504,37200174696]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r224,lpe36efc9ef6r267,lpe36efc9ef6r310,lpe36efc9ef6r238,lpe36efc9ef6r257,lpe36efc9ef6r193,lpe36efc9ef6r304,lpe36efc9ef6r306,lpe36efc9ef6r226],[6,4857501342,8367022368,225247542412,3317678252,26710636884,60,60252408120,50037159130,48226406180,96902312690,179521133572,34086363588,53198439672,24283436270,2394296991,8266705488]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r190,lpe36efc9ef6r198,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r310,lpe36efc9ef6r299,lpe36efc9ef6r238,lpe36efc9ef6r257,lpe36efc9ef6r193,lpe36efc9ef6r311,lpe36efc9ef6r226],[12,9715002684,16734044736,44264433920,106709674764,53421273768,120,120504816240,8739414142,-21667697394,117265542219,67799669019,359042267144,68172727176,106396879344,4788593982,16533410976]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r224,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r257,lpe36efc9ef6r193,lpe36efc9ef6r312,lpe36efc9ef6r313,lpe36efc9ef6r226],[3,2428750671,4183511184,18123402619,75068183751,13355318442,30,30126204060,195068174751,80375116225,216787395420,153608486546,29014666749,26599219836,36309438210,2394296991,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r249,lpe36efc9ef6r170,lpe36efc9ef6r250,lpe36efc9ef6r224,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r310,lpe36efc9ef6r238,lpe36efc9ef6r314,lpe36efc9ef6r283,lpe36efc9ef6r226],[27,21858756039,37651600656,128902178772,120197865978,270,13612958415,14177851125,149578892305,370119869170,310212048580,834348784370,136530826600,801656819874,152228333421,7935714504,37200174696]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r267,lpe36efc9ef6r310,lpe36efc9ef6r238,lpe36efc9ef6r314,lpe36efc9ef6r193,lpe36efc9ef6r308,lpe36efc9ef6r304,lpe36efc9ef6r306,lpe36efc9ef6r226],[18,14572504026,25101067104,525631149846,59990193886,80131910652,180,180757224360,144679218540,290706938070,538563400716,102259090764,159595319016,50037159130,22813149680,7182890973,24800116464]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r190,lpe36efc9ef6r198,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r310,lpe36efc9ef6r299,lpe36efc9ef6r238,lpe36efc9ef6r314,lpe36efc9ef6r193,lpe36efc9ef6r311,lpe36efc9ef6r226],[12,9715002684,16734044736,44264433920,106709674764,53421273768,120,120504816240,8739414142,-21667697394,117265542219,67799669019,359042267144,68172727176,106396879344,4788593982,16533410976]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r224,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r238,lpe36efc9ef6r314,lpe36efc9ef6r193,lpe36efc9ef6r312,lpe36efc9ef6r313,lpe36efc9ef6r226],[3,2428750671,4183511184,18123402619,75068183751,13355318442,30,30126204060,195068174751,80375116225,216787395420,153608486546,29014666749,26599219836,36309438210,2394296991,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r250,lpe36efc9ef6r267,lpe36efc9ef6r315,lpe36efc9ef6r228,lpe36efc9ef6r277,lpe36efc9ef6r316],[3,4183511184,735143295,29357119005,7198291936,23431336382,13423218282,26778536724,30,2394296991,3526984224,20084136040,-43515472422,-47925534909,-2428750671,4133352744,8317571523]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r250,lpe36efc9ef6r267,lpe36efc9ef6r315,lpe36efc9ef6r228,lpe36efc9ef6r277,lpe36efc9ef6r317,lpe36efc9ef6r165],[3,735143295,29357119005,7198291936,23431336382,13423218282,26778536724,30,2394296991,3526984224,20084136040,-43515472422,-47925534909,-2428750671,4133352744,8317571523,4183511184]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r11,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r249,lpe36efc9ef6r170,lpe36efc9ef6r250,lpe36efc9ef6r224,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r310,lpe36efc9ef6r315,lpe36efc9ef6r228,lpe36efc9ef6r277,lpe36efc9ef6r318,lpe36efc9ef6r283],[27,37651600656,128902178772,120197865978,270,13612958415,14177851125,149578892305,370119869170,310212048580,834348784370,136530826600,779798063835,-21858756039,37200174696,152228333421,7935714504]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r190,lpe36efc9ef6r39,lpe36efc9ef6r198,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r267,lpe36efc9ef6r310,lpe36efc9ef6r315,lpe36efc9ef6r228,lpe36efc9ef6r277,lpe36efc9ef6r318,lpe36efc9ef6r193,lpe36efc9ef6r308,lpe36efc9ef6r306],[6,8367022368,22813149680,152397233602,4787964842,26710636884,60,60252408120,48226406180,96902312690,174663632230,-4857501342,8266705488,34086363588,53198439672,24283436270,2394296991]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r190,lpe36efc9ef6r252,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r315,lpe36efc9ef6r228,lpe36efc9ef6r277,lpe36efc9ef6r318,lpe36efc9ef6r193,lpe36efc9ef6r319,lpe36efc9ef6r311,lpe36efc9ef6r92],[6,8367022368,108347707183,12366468300,26710636884,60,60252408120,84535844390,217298094960,174663632230,-4857501342,8266705488,34086363588,53198439672,32860652841,2394296991,320746574661]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r39,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r169,lpe36efc9ef6r224,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r315,lpe36efc9ef6r228,lpe36efc9ef6r277,lpe36efc9ef6r318,lpe36efc9ef6r193,lpe36efc9ef6r312,lpe36efc9ef6r313],[3,4183511184,18123402619,75068183751,13355318442,30,30126204060,195068174751,80375116225,216787395420,151179735875,-2428750671,4133352744,29014666749,26599219836,36309438210,2394296991]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r250,lpe36efc9ef6r267,lpe36efc9ef6r229,lpe36efc9ef6r230,lpe36efc9ef6r277,lpe36efc9ef6r320],[3,4183511184,735143295,29357119005,7198291936,23431336382,13423218282,26778536724,30,2394296991,3526984224,20084136040,-43515472422,-47115951352,809583557,4133352744,8317571523]⟩]
private theorem lpe36efc9ef6k19:FQ.allOk 16 lpe36efc9ef6c19=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c20:List FQ.C:=[⟨[lpe36efc9ef6r220,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r250,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r310,lpe36efc9ef6r229,lpe36efc9ef6r230,lpe36efc9ef6r277,lpe36efc9ef6r321,lpe36efc9ef6r165],[21,53673255759,282255950973,93487229094,210,16760078937,24688889568,261789710208,227852189016,48527252694,-82270430934,59549707902,-79244918200,5667084899,28933469208,11241736674,29284578288]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r198,lpe36efc9ef6r252,lpe36efc9ef6r155,lpe36efc9ef6r164,lpe36efc9ef6r158,lpe36efc9ef6r249,lpe36efc9ef6r250,lpe36efc9ef6r224,lpe36efc9ef6r289,lpe36efc9ef6r267,lpe36efc9ef6r310,lpe36efc9ef6r229,lpe36efc9ef6r230,lpe36efc9ef6r277,lpe36efc9ef6r322],[21,29284578288,247444611260,22393649949,93487229094,210,24688889568,16760078937,140588952280,202840395428,180934313426,396580416986,62281494508,348828534712,5667084899,28933469208,69022035747]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r221,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r155,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r250,lpe36efc9ef6r267,lpe36efc9ef6r310,lpe36efc9ef6r231,lpe36efc9ef6r232,lpe36efc9ef6r277],[3,4183511184,735143295,48325384969,51558673392,1251145654,3211924764,10143393678,30,2394296991,3526984224,20084136040,-21335281694,27725238410,1136402782,2428750671,4133352744]⟩]
private theorem lpe36efc9ef6k20:FQ.allOk 16 lpe36efc9ef6c20=true:=by decide +kernel
@[reducible] private noncomputable def lpe36efc9ef6c21:List FQ.C:=[⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r250,lpe36efc9ef6r166,lpe36efc9ef6r236,lpe36efc9ef6r165,lpe36efc9ef6r323,lpe36efc9ef6r324,lpe36efc9ef6r242],[6,4857501342,1470286590,58714238010,14396583872,46862672764,26846436564,53557073448,60,4788593982,7053968448,40168272080,90993568476,66540572184,8367022368,21757736211,21757736211,8266705488]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r250,lpe36efc9ef6r166,lpe36efc9ef6r236,lpe36efc9ef6r260,lpe36efc9ef6r323,lpe36efc9ef6r325,lpe36efc9ef6r246],[6,4857501342,1470286590,58714238010,14396583872,46862672764,26846436564,53557073448,60,4788593982,7053968448,40168272080,90993568476,66540572184,8367022368,21757736211,21757736211,8266705488]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r250,lpe36efc9ef6r166,lpe36efc9ef6r236,lpe36efc9ef6r260,lpe36efc9ef6r323,lpe36efc9ef6r326,lpe36efc9ef6r246],[6,4857501342,1470286590,58714238010,14396583872,46862672764,26846436564,53557073448,60,4788593982,7053968448,40168272080,90993568476,66540572184,8367022368,21757736211,21757736211,8266705488]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r153,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r44,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r159,lpe36efc9ef6r250,lpe36efc9ef6r235,lpe36efc9ef6r236,lpe36efc9ef6r237,lpe36efc9ef6r327,lpe36efc9ef6r238,lpe36efc9ef6r323,lpe36efc9ef6r240],[3,2428750671,735143295,27433018689,4496075720,17851394162,30,2394296991,3526984224,47360782092,16734044736,28705528002,15416000968,15930184808,4183511184,8066071134,4183511184,4133352744]⟩,⟨[lpe36efc9ef6r220,lpe36efc9ef6r179,lpe36efc9ef6r11,lpe36efc9ef6r39,lpe36efc9ef6r252,lpe36efc9ef6r222,lpe36efc9ef6r164,lpe36efc9ef6r157,lpe36efc9ef6r158,lpe36efc9ef6r250,lpe36efc9ef6r223,lpe36efc9ef6r236,lpe36efc9ef6r263,lpe36efc9ef6r165,lpe36efc9ef6r327,lpe36efc9ef6r227,lpe36efc9ef6r328,lpe36efc9ef6r323],[6,1470286590,58714238010,14396583872,46862672764,26710636884,60,4788593982,7053968448,40168272080,4857501342,12847699056,26846436564,3142697133,5224325235,95851069818,8266705488,21757736211]⟩]
private theorem lpe36efc9ef6k21:FQ.allOk 17 lpe36efc9ef6c21=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x227tr0:MixRules62 .psi 256 ⟨36564243059,32112470245,-39999997000,6762262452,25595252838,-32357514890,-5511116798,0,809583557,32602562655,798098997,1175661408,-13844720202,10,1394503728,0,0⟩ 1377784248:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe36efc9ef6k10 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe36efc9ef6k10 1 ζ h.q.hc h.q.hi h.q.hs h.bi h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpe36efc9ef6k7 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpe36efc9ef6k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (130) with d3x0|d3x0
      ·rcases step53 b (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.floor ezr erz z0x0 d1x1 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ezr erz az hz.hw z0x0 d1x1 d2x1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.pay.floor ez ezr erz az hz.hw z0x0 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpe36efc9ef6k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpe36efc9ef6k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpe36efc9ef6k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut erz z0x0 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut erz z0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpe36efc9ef6k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpe36efc9ef6k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpe36efc9ef6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpe36efc9ef6k2 0 d1x1 d4x0)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpe36efc9ef6k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpe36efc9ef6k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 0 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 1 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 2 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 3 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 5 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpe36efc9ef6k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpe36efc9ef6k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpe36efc9ef6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpe36efc9ef6k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpe36efc9ef6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpe36efc9ef6k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 0 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d2x1 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpe36efc9ef6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpe36efc9ef6k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 4 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpe36efc9ef6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpe36efc9ef6k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 7 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez ezr erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpe36efc9ef6k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpe36efc9ef6k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpe36efc9ef6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpe36efc9ef6k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k12 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpe36efc9ef6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpe36efc9ef6k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 12 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpe36efc9ef6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpe36efc9ef6k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 15 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpe36efc9ef6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpe36efc9ef6k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 0 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez ezr erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpe36efc9ef6k7 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpe36efc9ef6k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpe36efc9ef6k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpe36efc9ef6k7 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpe36efc9ef6k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpe36efc9ef6k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k14 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k15 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k15 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe36efc9ef6k10 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe36efc9ef6k10 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe36efc9ef6k10 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz d0x0 d0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 0 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor uv av uk cm hg ie d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k15 2 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg ie z0x0 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpe36efc9ef6k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k15 3 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv ie z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k15 4 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv ie z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k15 5 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv ie z0x0 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpe36efc9ef6k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 5 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lpe36efc9ef6k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k15 6 ζ h.q.hi h.bi h.so h.cz h.pay.pos ut uv cm hg ie gr her d0x0 d0x1 d1x2
    ·exact False.elim (FQ.f3 lpe36efc9ef6k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lpe36efc9ef6k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 6 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 7 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 8 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpe36efc9ef6k21 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 9 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg ie hk hL d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lpe36efc9ef6k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpe36efc9ef6k21 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 10 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg ie hk wax1 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpe36efc9ef6k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpe36efc9ef6k21 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 11 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv ie hk g0x0 wax1 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpe36efc9ef6k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpe36efc9ef6k21 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur hk rv lmu g0x0 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k15 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv g0x0 wax0 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe36efc9ef6k21 4 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hs hL lmu2 g0x0 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 12 ζ h.q.hi h.bi h.so h.cz h.pay.pos ut uv ur cm ie hs rv lmu2 g0x0 y2 d0x0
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
   ·exact False.elim (FQ.f8 lpe36efc9ef6k7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpe36efc9ef6k7 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 13 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lpe36efc9ef6k8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact False.elim (FQ.f9 lpe36efc9ef6k8 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 14 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 la high.eq g0x0 wax0 d0x1 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k15 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 d0x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k16 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 d0x1 d2x0 d3x1 d3x2
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lpe36efc9ef6k5 0 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 0 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 d0x1 d2x0 d2x1 d2x5 d3x0
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·rcases step53 k (165) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lpe36efc9ef6k7 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lpe36efc9ef6k8 2 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 2 ζ h.q.hc h.q.hL h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos ut av hg ie high.eq wax0 d0x2 d2x0 d3x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·exact False.elim (FQ.f2 lpe36efc9ef6k1 3 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe36efc9ef6k15 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ie g0x0 wax0 d0x2 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 d0x2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg ie high.eq wax0 d0x2 d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 d0x2 d2x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpe36efc9ef6k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·rcases splitGap53 h.modT (by decide) (87) with d5x0|d5x0
         ·rcases step53 r (170) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lpe36efc9ef6k5 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d6x0)
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 a (0) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 7 ζ h.q.hc h.q.hi h.bi h.cz high.eq g0x0 wax1 d1x1 d2x0 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 8 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
           ·exact False.elim (FQ.f6 lpe36efc9ef6k5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d4x0 d7x2)
         ·rcases step53 p (283) with d6x0|d6x0
          ·rcases step53 r (170) with d7x0|d7x0
           ·exact False.elim (FQ.f6 lpe36efc9ef6k5 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d7x0)
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·rcases step53 T (355) with d9x0|d9x0
             ·rcases splitGap53 h.modT (by decide) (88) with d10x0|d10x0
              ·exact False.elim (FQ.f11 lpe36efc9ef6k9 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d1x1 d4x0 d6x0 d7x0 d10x0)
              ·exact False.elim (FQ.f2 lpe36efc9ef6k1 4 un d9x0 d10x0)
             ·rcases step53 k (212) with d10x0|d10x0
              ·exact False.elim (FQ.f8 lpe36efc9ef6k7 6 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d10x0)
              ·rcases step53 b (0) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·exact False.elim (FQ.f8 lpe36efc9ef6k7 7 h.pay.floor high.eq high.w5 g0x0 wax0 d4x0 d6x0 d10x0 d12x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 9 ζ h.q.hc h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d7x0 d8x0 d10x0 d11x0 d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 10 ζ h.q.hc h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d7x0 d8x0 d10x0 d11x0
            ·exact False.elim (FQ.f6 lpe36efc9ef6k5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d4x0 d8x2)
          ·rcases step53 r (170) with d7x0|d7x0
           ·exact False.elim (FQ.f6 lpe36efc9ef6k5 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d7x0)
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·rcases step53 T (352) with d9x0|d9x0
             ·rcases step53 p (286) with d10x0|d10x0
              ·rcases step53 b (0) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·exact False.elim (FQ.f8 lpe36efc9ef6k7 8 h.pay.floor high.eq high.w5 g0x0 wax0 d4x0 d7x0 d10x0 d12x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 11 ζ h.q.hc h.cz ie lm high.eq g0x0 wax0 wax1 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d11x0 d12x0
               ·rcases step53 k (212) with d12x0|d12x0
                ·exact False.elim (FQ.f8 lpe36efc9ef6k7 6 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d12x0)
                ·exact False.elim (FQ.f11 lpe36efc9ef6k9 1 h.q.he.2 h.bi un high.eq g0x0 wax0 d1x1 d4x0 d9x0 d10x0 d11x0 d12x0)
              ·rcases step53 b (0) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 12 ζ h.q.hc h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 d2x2 d3x0 d4x0 d5x0 d7x0 d8x0 d11x0 d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 13 ζ h.q.hc h.cz ie lm high.eq g0x0 wax0 wax1 d2x2 d3x0 d5x0 d7x0 d8x0 d10x0 d11x0 d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 14 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 d2x2 d3x0 d4x0 d5x0 d7x0 d8x0 d10x0 d11x0
             ·rcases step53 b (0) with d10x0|d10x0
              ·rcases step53 i (0) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k17 15 ζ h.q.hc h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 d2x2 d3x0 d4x0 d7x0 d8x0 d9x0 d10x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 0 ζ h.q.hc h.cz ie lm high.eq g0x0 wax0 wax1 d2x2 d3x0 d6x0 d7x0 d8x0 d9x0 d10x0 d11x0
              ·rcases step53 k (212) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lpe36efc9ef6k7 6 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 1 ζ h.q.hc h.bi h.cz high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d6x0 d7x0 d8x0 d10x0 d11x0
            ·exact False.elim (FQ.f6 lpe36efc9ef6k5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d4x0 d8x2)
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 p (304) with d6x0|d6x0
          ·rcases step53 T (340) with d7x0|d7x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact False.elim (FQ.f11 lpe36efc9ef6k9 2 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d6x0 d7x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 2 ζ h.q.hc h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 3 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d4x0 d5x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 4 ζ h.q.hc h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d8x0
          ·rcases step53 k (213) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 5 ζ h.q.hc h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·exact False.elim (FQ.f9 lpe36efc9ef6k8 3 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d4x0 d6x0 d7x0)
           ·rcases step53 r (172) with d8x0|d8x0
            ·exact False.elim (FQ.f7 lpe36efc9ef6k6 0 h.q.hv.1 ya hg ie lm d4x0 d7x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 7 ζ h.q.hc h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 8 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor um high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x2 d6x0
       ·exact False.elim (FQ.f1 lpe36efc9ef6k0 0 d0x0 d3x4)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lpe36efc9ef6k5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact False.elim (FQ.f5 lpe36efc9ef6k4 0 h.q.ha hg high.eq d0x1 d2x0 d3x0)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 p (825) with d5x0|d5x0
         ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
          ·rcases step53 p (798) with d7x0|d7x0
           ·exact False.elim (FQ.f9 lpe36efc9ef6k8 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d6x0 d7x0)
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 9 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x2 d1x2 d3x0 d4x0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 10 ζ h.q.hc h.q.he.2 h.q.ha h.bi h.cz ut g0x0 wax1 d0x0 d0x3 d1x0 d1x2 d4x0 d5x0 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2 d4x0 d6x0
         ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 12 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x2 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 14 ζ h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 wax0 wax1 d0x3 d1x2 d4x0 d4x1 d4x5
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·rcases step53 k (213) with d5x0|d5x0
         ·exact False.elim (FQ.f8 lpe36efc9ef6k7 9 lm high.eq g0x0 wax0 d0x1 d2x0 d4x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k18 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x3 d1x2 d2x0 d3x0 d5x0
        ·exact False.elim (FQ.f3 lpe36efc9ef6k2 4 h.q.he.2 d0x1 d2x0 d4x0)
       ·exact False.elim (FQ.f4 lpe36efc9ef6k3 0 h.q.he.2 h.bi d0x1 d2x0 d3x0)
      ·exact False.elim (FQ.f6 lpe36efc9ef6k5 4 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpe36efc9ef6k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie high.eq high.w2 g0x0 wax0 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz ut lm high.eq high.w2 high.w5 g0x0 wax0 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpe36efc9ef6k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 ge8 d0x0 d0x1 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz ut lm high.eq high.w2 high.w5 g0x0 ge8 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 9 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 10 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpe36efc9ef6k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 11 ζ h.q.hL h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 g0x1 y2 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 12 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 13 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3 d2x0
     ·exact False.elim (FQ.f6 lpe36efc9ef6k5 4 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 14 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 14 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k19 15 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k20 0 ζ h.q.he.1 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k20 1 ζ h.q.hL h.q.hv.2 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpe36efc9ef6k20 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x227tr0
