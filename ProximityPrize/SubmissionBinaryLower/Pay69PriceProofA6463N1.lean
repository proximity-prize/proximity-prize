import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsPay69PriceProofA6463N1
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
private noncomputable def fg73r4:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r5:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def fg73r6:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def fg73r7:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fg73r8:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def fg73r9:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r10:FQ.R:=.le (.v 1) (.k 355)
private noncomputable def fg73r11:FQ.R:=.le (.mul (4) (.add (.k 88) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def fg73r12:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def fg73r13:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r16:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def fg73r17:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def fg73r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def fg73r19:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def fg73r20:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 4)
private noncomputable def fg73r21:FQ.R:=.le (.v 3) (.k 172)
private noncomputable def fg73r22:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def fg73r23:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def fg73r24:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 256))
private noncomputable def fg73r25:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 31))
private noncomputable def fg73r26:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r27:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r28:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def fg73r29:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def fg73r30:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def fg73r31:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def fg73r32:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r33:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def fg73r34:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def fg73r35:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def fg73r36:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fg73r37:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def fg73r38:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def fg73r39:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r40:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r41:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def fg73r42:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def fg73r43:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def fg73r44:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def fg73r45:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def fg73r46:FQ.R:=.le (.v 6) (.k 172)
private noncomputable def fg73r47:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def fg73r48:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def fg73r49:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def fg73r50:FQ.R:=.le (.v 4) (.k 170)
private noncomputable def fg73r51:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def fg73r52:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def fg73r53:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def fg73r54:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 85))
private noncomputable def fg73r55:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r56:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r57:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r58:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def fg73r59:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def fg73r60:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def fg73r61:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def fg73r62:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r63:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def fg73r64:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def fg73r65:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fg73r66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def fg73r67:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def fg73r68:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def fg73r69:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def fg73r70:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def fg73r71:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def fg73r72:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 256))
private noncomputable def fg73r73:FQ.R:=.le (.v 7) (.k 212)
private noncomputable def fg73r74:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def fg73r75:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def fg73r76:FQ.R:=.eq (.v 2) (.k 256)
private noncomputable def fg73r77:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def fg73r78:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def fg73r79:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fg73r80:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def fg73r81:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def fg73r82:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def fg73r83:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def fg73r84:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def fg73r85:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def fg73r86:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def fg73r87:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def fg73r88:FQ.R:=.le (.v 8) (.k 213)
private noncomputable def fg73r89:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def fg73r90:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def fg73r91:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def fg73r92:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def fg73r93:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def fg73r94:FQ.R:=.eq (.v 5) (.k 256)
private noncomputable def fg73r95:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def fg73r96:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def fg73r97:FQ.R:=.le (.v 10) (.k 304)
private noncomputable def fg73r98:FQ.R:=.le (.v 9) (.k 340)
private noncomputable def fg73r99:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (331860259) (.sub (.v 0) (.v 1))) (.mul (259658113) (.v 1))) (.mul (-357899620) (.v 2))) (.mul (102561443) (.v 3))) (.mul (191191208) (.sub (.v 4) (.v 5)))) (.mul (-293736650) (.v 6))) (.mul (88673316) (.v 7))) (.mul (5960751) (.v 8))) (.mul (8877868) (.v 9))) (.mul (44216482) (.v 10))) (.mul (11076231) (.v 11))) (.mul (6888295) (.v 12))) (.mul (7369397) (.v 13))) (.k 0)
private noncomputable def fg73r100:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r101:FQ.R:=.le (.neg (.k 256)) (.v 11)
private noncomputable def fg73r102:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r103:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r104:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r105:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r106:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r107:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r108:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def fg73r109:FQ.R:=.le (.mul (-4) (.k 256)) (.v 13)
private noncomputable def fg73r110:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r111:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r112:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def fg73r113:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 14))
private noncomputable def fg73r114:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r115:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r116:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r117:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r118:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 14)) (.v 0))
private noncomputable def fg73r119:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 14)) (.k 0)
private noncomputable def fg73r120:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r121:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r122:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r123:FQ.R:=.le (.k 256) (.v 10)
private noncomputable def fg73r124:FQ.R:=.le (.mul (-6) (.k 256)) (.v 13)
private noncomputable def fg73r125:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def fg73r126:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 14))) (.neg (.k 256))
private noncomputable def fg73r127:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fg73r128:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r129:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 14))
private noncomputable def fg73r130:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r131:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fg73r132:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r133:FQ.R:=.le (.v 14) (.neg (.k 1))
private noncomputable def fg73r134:FQ.R:=.le (.v 2) (.add (.v 3) (.v 14))
private noncomputable def fg73r135:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fg73r136:FQ.R:=.le (.mul (-2) (.k 256)) (.v 12)
private noncomputable def fg73r137:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r138:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 14)) (.v 0))
private noncomputable def fg73r139:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 14))) (.mul (-2) (.k 256))
private noncomputable def fg73r140:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 14))))) (.v 13)
private noncomputable def fg73r141:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r142:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def fg73r143:FQ.R:=.le (.sub (.mul (2) (.v 14)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def fg73r144:FQ.R:=.le (.v 14) (.add (.v 4) (.v 0))
private noncomputable def fg73r145:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k 256)
private noncomputable def fg73r146:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 8)
private noncomputable def fg73r147:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 8) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r148:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r149:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.k 256)
private noncomputable def fg73r150:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 8) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r151:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 15)))
private noncomputable def fg73r152:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 14))) (.mul (2) (.v 15))
private noncomputable def fg73r153:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 8))
private noncomputable def fg73r154:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fg73r155:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r156:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r157:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 15)) (.v 0))
private noncomputable def fg73r158:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r159:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 15)))))
private noncomputable def fg73r160:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r161:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 15))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r162:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 15))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r163:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 14))))) (.mul (2) (.v 8))
private noncomputable def fg73r164:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r165:FQ.R:=.le (.v 15) (.add (.v 4) (.v 0))
private noncomputable def fg73r166:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fg73r167:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 14)))))
private noncomputable def fg73r168:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 15)))))
private noncomputable def fg73r169:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r170:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 14))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r171:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 14))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r172:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def fg73r173:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 8))
private noncomputable def fg73r174:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 14))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 8))
private noncomputable def fg73r175:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 14)))))
private noncomputable def fg73r176:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r177:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 14))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 8))
private noncomputable def fg73r178:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 8) (.mul (8) (.v 9))) (.mul (4) (.v 5))))
private noncomputable def fg73r179:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 14)))
private noncomputable def fg73r180:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fg73r181:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fg73r182:FQ.R:=.le (.v 9) (.k 10)
private noncomputable def fg73r183:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (331860259) (.sub (.v 0) (.v 1))) (.mul (259658113) (.v 1))) (.mul (-357899620) (.v 2))) (.mul (102561443) (.v 3))) (.mul (191191208) (.sub (.v 4) (.v 5)))) (.mul (-293736650) (.v 6))) (.mul (88673316) (.v 7))) (.mul (512590971) (.v 6))) (.mul (5960751) (.v 8))) (.mul (8877868) (.v 9))) (.mul (-175504765) (.v 10))) (.mul (44216482) (.v 11))) (.mul (11076231) (.v 12))) (.mul (6888295) (.v 13))) (.mul (7369397) (.v 14))) (.k 0)
private noncomputable def fg73r184:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def fg73r185:FQ.R:=.le (.sub (.v 10) (.k 256)) (.v 7)
private noncomputable def fg73r186:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r187:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 14)
private noncomputable def fg73r188:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def fg73r189:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 15))
private noncomputable def fg73r190:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fg73r191:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def fg73r192:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fg73r193:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def fg73r194:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul (2) (.k 256))
private noncomputable def fg73r195:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r196:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 15))
private noncomputable def fg73r197:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r198:FQ.R:=.eq (.v 10) (.k 256)
private noncomputable def fg73r199:FQ.R:=.le (.mul (4) (.k 256)) (.v 12)
private noncomputable def fg73r200:FQ.R:=.le (.mul (3) (.k 256)) (.v 13)
private noncomputable def fg73r201:FQ.R:=.le (.mul (15) (.k 256)) (.v 14)
private noncomputable def fg73r202:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul (5) (.k 256))
private noncomputable def fg73r203:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def fg73r204:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r205:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def fg73r206:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r207:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 16))
private noncomputable def fg73r208:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def fg73r209:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 0)
private noncomputable def fg73r210:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def fg73r211:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 15)) (.add (.v 16) (.v 4))
private noncomputable def fg73r212:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 256)
private noncomputable def fg73r213:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def fg73r214:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r215:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fg73r216:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fg73r217:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def fg73r218:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def fg73r219:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r220:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def fg73r221:FQ.R:=.le (.mul (2) (.k 256)) (.v 12)
private noncomputable def fg73r222:FQ.R:=.le (.mul (0) (.k 256)) (.v 14)
private noncomputable def fg73r223:FQ.R:=.le (.v 16) (.mul (3) (.k 256))
private noncomputable def fg73r224:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def fg73r225:FQ.R:=.le (.mul (7) (.k 256)) (.v 14)
private noncomputable def fg73r226:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 12)
private noncomputable def fg73r227:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 256))) (.v 13)
private noncomputable def fg73r228:FQ.R:=.le (.mul (2) (.k 256)) (.v 10)
private noncomputable def fg73r229:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) (.v 16))) (.v 14)
private noncomputable def fg73r230:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 10)) (.k 256))
private noncomputable def fg73r231:FQ.R:=.le (.mul (4) (.v 10)) (.v 12)
private noncomputable def fg73r232:FQ.R:=.le (.mul (4) (.v 10)) (.v 16)
private noncomputable def fg73r233:FQ.R:=.eq (.v 7) (.v 10)
private noncomputable def fg73r234:FQ.R:=.eq (.v 10) (.mul (3) (.k 256))
private noncomputable def fg73r235:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 7))
private noncomputable def fg73r236:FQ.R:=.le (.mul (4) (.k 256)) (.v 7)
private noncomputable def fg73r237:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 15)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fg73r238:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 15)
private noncomputable def fg73r239:FQ.R:=.eq (.v 15) (.sub (.add (.mul (2) (.v 10)) (.v 16)) (.v 4))
private noncomputable def fg73r240:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul (3) (.k 256))
private noncomputable def fg73r241:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul (4) (.k 256))
private noncomputable def fg73r242:FQ.R:=.le (.mul (3) (.k 256)) (.v 14)
private noncomputable def fg73r243:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 89))
private noncomputable def fg73r244:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fg73r245:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fg73r246:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r247:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fg73r248:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul (6) (.k 256))
private noncomputable def fg73r249:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 8)
private noncomputable def fg73r250:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def fg73r251:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 87))
private noncomputable def fg73r252:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fg73r253:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fg73r254:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fg73r255:FQ.R:=.eq (.v 16) (.sub (.add (.mul (2) (.v 10)) (.v 15)) (.v 4))
private noncomputable def fg73r256:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul (6) (.k 256))
private noncomputable def fg73r257:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 8)
private noncomputable def fg73r258:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fg73r259:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 88))
private noncomputable def fg73r260:FQ.R:=.le (.v 8) (.k 286)
private noncomputable def fg73r261:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fg73r262:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fg73r263:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def fg73r264:FQ.R:=.le (.add (.k 286) (.k 1)) (.v 8)
private noncomputable def fg73r265:FQ.R:=.le (.add (.k 355) (.k 1)) (.v 9)
private noncomputable def fg73r266:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def fg73r267:FQ.R:=.le (.mul (5) (.v 15)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r268:FQ.R:=.le (.v 8) (.k 304)
private noncomputable def fg73r269:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def fg73r270:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r271:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def fg73r272:FQ.R:=.le (.add (.k 304) (.k 1)) (.v 8)
private noncomputable def fg73r273:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def fg73r274:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 86))
private noncomputable def fg73r275:FQ.R:=.le (.mul (2) (.add (.k 86) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r276:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 15)) (.v 6)) (.v 16))
private noncomputable def fg73r277:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fg73r278:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 8))
private noncomputable def fg73r279:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 8))
private noncomputable def fg73r280:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 8))
private noncomputable def fg73r281:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fg73r282:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r283:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 8))
private noncomputable def fg73r284:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fg73r285:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 8)
private noncomputable def fg73r286:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def fg73r287:FQ.R:=.le (.v 16) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r288:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def fg73r289:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def fg73r290:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 16)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fg73r291:FQ.R:=.eq (.v 10) (.mul (2) (.k 256))
private noncomputable def fg73r292:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def fg73r293:FQ.R:=.le (.mul (4) (.k 256)) (.v 10)
private noncomputable def fg73r294:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 16))
private noncomputable def fg73r295:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def fg73r296:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 16)) (.v 4))) (.v 17)
private noncomputable def fg73r297:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def fg73r298:FQ.R:=.le (.v 17) (.mul (3) (.k 256))
private noncomputable def fg73r299:FQ.R:=.le (.mul (3) (.v 16)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def fg73r300:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 12)
private noncomputable def fg73r301:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 256))) (.v 13)
private noncomputable def fg73r302:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) (.v 17))) (.v 14)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩]
private theorem fg73k0:FQ.allOk 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r4,fg73r5,fg73r6],[2,1,1]⟩,⟨[fg73r1,fg73r7,fg73r8],[2,1,1]⟩,⟨[fg73r9,fg73r10,fg73r11],[2,1,1]⟩,⟨[fg73r9,fg73r12,fg73r13],[2,1,1]⟩]
private theorem fg73k1:FQ.allOk 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r14,fg73r15],[1,1]⟩]
private theorem fg73k2:FQ.allOk 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r16,fg73r17,fg73r18,fg73r19,fg73r20,fg73r21],[8,-4,1,4,4,8]⟩]
private theorem fg73k3:FQ.allOk 5 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r9,fg73r22,fg73r23,fg73r24,fg73r25],[4,4,4,1,4]⟩,⟨[fg73r9,fg73r26,fg73r27,fg73r28,fg73r29,fg73r30,fg73r31],[3,2,3,4,1,1,6]⟩,⟨[fg73r4,fg73r32,fg73r33,fg73r28,fg73r34,fg73r35,fg73r36],[5,3,3,4,1,6,3]⟩,⟨[fg73r4,fg73r32,fg73r37,fg73r38,fg73r39,fg73r40],[2,1,1,1,-3,1]⟩]
private theorem fg73k4:FQ.allOk 6 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r9,fg73r41,fg73r28,fg73r42,fg73r43,fg73r44,fg73r45,fg73r46],[3,3,4,3,1,2,3,8]⟩,⟨[fg73r9,fg73r26,fg73r27,fg73r28,fg73r47,fg73r48,fg73r49,fg73r50],[3,3,5,6,1,-1,1,9]⟩,⟨[fg73r4,fg73r51,fg73r28,fg73r52,fg73r53,fg73r54,fg73r55,fg73r40],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem fg73k5:FQ.allOk 7 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r9,fg73r32,fg73r33,fg73r56,fg73r57,fg73r58,fg73r59,fg73r60,fg73r61],[1,51,43,2,2,1,4,-1,1]⟩,⟨[fg73r9,fg73r26,fg73r27,fg73r56,fg73r62,fg73r63,fg73r64,fg73r65,fg73r66],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r9,fg73r26,fg73r27,fg73r56,fg73r62,fg73r63,fg73r64,fg73r65,fg73r67],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r9,fg73r26,fg73r68,fg73r69,fg73r70,fg73r71,fg73r72,fg73r73],[12,8,4,4,12,8,-3,12]⟩,⟨[fg73r4,fg73r74,fg73r75,fg73r76,fg73r77,fg73r78,fg73r79,fg73r80],[14,4,12,8,-3,6,6,12]⟩]
private theorem fg73k6:FQ.allOk 8 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r9,fg73r81,fg73r82,fg73r83,fg73r84,fg73r85,fg73r86,fg73r87,fg73r88,fg73r89],[3,1,3,1,4,4,-1,2,4,1]⟩]
private theorem fg73k7:FQ.allOk 9 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r9,fg73r32,fg73r90,fg73r91,fg73r92,fg73r93,fg73r94,fg73r95,fg73r96,fg73r97,fg73r98,fg73r88],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
private theorem fg73k8:FQ.allOk 11 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r99,fg73r100,fg73r101,fg73r102,fg73r9,fg73r103,fg73r104,fg73r105,fg73r106,fg73r107,fg73r108,fg73r109,fg73r110,fg73r111,fg73r112],[1,88673316,11076231,102545442,157096670,72202146,44216482,5960751,70874029,102561443,6888295,7369397,357899620,191191208,8877868]⟩]
private theorem fg73k9:FQ.allOk 14 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r99,fg73r100,fg73r9,fg73r103,fg73r113,fg73r104,fg73r105,fg73r114,fg73r115,fg73r116,fg73r117,fg73r118,fg73r119,fg73r120,fg73r121,fg73r122],[2,177346632,84603659,144388291,16001,88432964,11921502,17755736,152808736,229605682,152792735,205074883,-205090884,22152462,13776590,14738794]⟩,⟨[fg73r99,fg73r100,fg73r9,fg73r103,fg73r113,fg73r105,fg73r114,fg73r115,fg73r116,fg73r117,fg73r118,fg73r119,fg73r120,fg73r121,fg73r123,fg73r124],[2,177346632,84603659,144388291,16001,11921502,17755736,152808736,229605682,152792735,205074883,-205090884,22152462,13776590,88432964,14738794]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r102,fg73r9,fg73r103,fg73r113,fg73r104,fg73r105,fg73r125,fg73r126,fg73r108,fg73r109,fg73r127,fg73r111,fg73r110],[12,1064079792,132914772,820299532,2295405812,456179980,410245772,530597784,71529012,1147147248,-102561443,82659540,88432764,1040612832,2704540268,2653812352]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r9,fg73r103,fg73r104,fg73r105,fg73r114,fg73r126,fg73r108,fg73r109,fg73r128,fg73r55,fg73r129,fg73r130,fg73r131],[2,177346632,22152462,519316226,144404292,88432964,11921502,17755736,95595604,13776590,14738794,676135067,715799240,293752651,382382416,587473300]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r9,fg73r103,fg73r104,fg73r105,fg73r125,fg73r132,fg73r126,fg73r108,fg73r109,fg73r127,fg73r111,fg73r133,fg73r134],[8,709386528,88609848,3508799380,577617168,353731856,47686008,764764832,1431534476,152792735,55106360,58955176,693741888,918358724,820491544,1431662484]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r102,fg73r9,fg73r103,fg73r113,fg73r104,fg73r105,fg73r126,fg73r108,fg73r109,fg73r135,fg73r110,fg73r130,fg73r111],[12,1064079792,132914772,820299532,2295405812,456179980,410245772,530597784,71529012,-102561443,82659540,88432764,106534416,2653812352,2294294496,2704540268]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r9,fg73r103,fg73r105,fg73r106,fg73r125,fg73r137,fg73r107,fg73r132,fg73r138,fg73r126,fg73r123,fg73r124],[1,88673316,11076231,6888295,259642112,72202146,5960751,6711059,8877868,64162970,102561443,293736650,191191208,47797802,44216482,7369397]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r9,fg73r103,fg73r104,fg73r105,fg73r106,fg73r125,fg73r137,fg73r107,fg73r132,fg73r138,fg73r139,fg73r140],[1,88673316,11076231,6888295,259642112,72202146,44216482,5960751,6711059,8877868,64162970,102561443,293736650,191191208,47797802,7369397]⟩]
private theorem fg73k10:FQ.allOk 15 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r27,fg73r141,fg73r103,fg73r104,fg73r142,fg73r132,fg73r117,fg73r118,fg73r143,fg73r144,fg73r145,fg73r109,fg73r146],[4,354693264,44304924,27553180,677937184,308062804,288808584,176865928,14965136,121648584,337993076,655950464,59354476,347840068,-221270395,29477588,8877868]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r27,fg73r141,fg73r103,fg73r104,fg73r132,fg73r117,fg73r118,fg73r143,fg73r144,fg73r145,fg73r109,fg73r147,fg73r146],[12,1064079792,132914772,82659540,1614787744,565025148,866425752,530597784,724109016,1013979228,1578757856,357645060,1432613740,-723671729,88432764,14965136,26633604]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r102,fg73r27,fg73r103,fg73r104,fg73r148,fg73r114,fg73r115,fg73r132,fg73r117,fg73r149,fg73r109,fg73r150,fg73r151],[2,177346632,22152462,13776590,70240982,44731304,144404292,88432964,383945416,17755736,143952376,234195752,263167396,-201907293,14738794,3973834,443552926]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r27,fg73r141,fg73r103,fg73r104,fg73r125,fg73r132,fg73r118,fg73r145,fg73r109,fg73r127,fg73r152,fg73r153,fg73r154],[8,709386528,88609848,55106360,1020749678,1234084453,577617168,353731856,764764832,100549642,2130128538,-443552926,58955176,693741888,60471623,23843004,359373286]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r155,fg73r27,fg73r156,fg73r141,fg73r103,fg73r104,fg73r148,fg73r125,fg73r157,fg73r149,fg73r109,fg73r127,fg73r158],[4,354693264,44304924,27553180,546664392,811004728,229961464,287904752,288808584,176865928,119215020,382382416,1125535892,-221776463,29477588,346870944,11921502]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r155,fg73r27,fg73r156,fg73r103,fg73r104,fg73r148,fg73r114,fg73r115,fg73r117,fg73r157,fg73r149,fg73r109,fg73r159],[4,354693264,44304924,27553180,357709064,1148384192,229961464,288808584,176865928,119215020,35511472,287904752,526334792,648675812,-221776463,29477588,11921502]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r155,fg73r27,fg73r156,fg73r141,fg73r103,fg73r104,fg73r125,fg73r118,fg73r145,fg73r109,fg73r127,fg73r152,fg73r160],[4,354693264,44304924,27553180,189019332,334144648,229961464,347512262,288808584,176865928,382382416,767890832,-221776463,29477588,346870944,178822530,11921502]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r155,fg73r27,fg73r156,fg73r103,fg73r104,fg73r148,fg73r114,fg73r115,fg73r117,fg73r157,fg73r149,fg73r109,fg73r161],[4,354693264,44304924,27553180,397447404,1148384192,229961464,288808584,176865928,79476680,35511472,287904752,526334792,648675812,-221776463,29477588,1986917]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r155,fg73r27,fg73r156,fg73r103,fg73r104,fg73r148,fg73r114,fg73r115,fg73r117,fg73r157,fg73r149,fg73r109,fg73r162],[8,709386528,88609848,55106360,953848168,2614675104,459922928,577617168,353731856,79476680,71022944,575809504,1052669584,1456304984,-443552926,58955176,1986917]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r155,fg73r141,fg73r103,fg73r104,fg73r125,fg73r118,fg73r144,fg73r145,fg73r109,fg73r127,fg73r163,fg73r164,fg73r154],[40,3546932640,443049240,275531800,1038663995,7478276800,2888085840,1768659280,3823824160,8073276490,967153550,-2217764630,294775880,3468709440,27686611,91528409,1745882420]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r155,fg73r156,fg73r141,fg73r103,fg73r104,fg73r148,fg73r125,fg73r157,fg73r165,fg73r149,fg73r109,fg73r127,fg73r158],[4,354693264,44304924,27553180,141162028,229961464,287904752,288808584,176865928,119215020,382382416,720033528,405502364,-221776463,29477588,346870944,11921502]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r141,fg73r103,fg73r104,fg73r125,fg73r117,fg73r118,fg73r145,fg73r109,fg73r127,fg73r163,fg73r166,fg73r167,fg73r154],[40,3546932640,443049240,275531800,7530146260,2888085840,1768659280,2045125440,1778698720,5379293680,-2217764630,294775880,1690010720,27686611,1707188275,91528409,1745882420]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r156,fg73r141,fg73r103,fg73r104,fg73r148,fg73r125,fg73r157,fg73r149,fg73r109,fg73r127,fg73r166,fg73r168,fg73r159],[100,8867331600,1107623100,688829500,5270463560,13636942840,7220214600,4421648200,3458948540,9559560400,15259749220,-5544411575,736939700,8671773600,5172789280,23928652,274108898]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r156,fg73r141,fg73r103,fg73r104,fg73r125,fg73r117,fg73r118,fg73r145,fg73r109,fg73r127,fg73r163,fg73r166,fg73r169],[4,354693264,44304924,27553180,110746444,633799606,288808584,176865928,370632210,11750206,648675812,-221776463,29477588,335120738,5960751,186679277,5960751]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r141,fg73r103,fg73r104,fg73r125,fg73r117,fg73r118,fg73r145,fg73r109,fg73r127,fg73r163,fg73r166,fg73r170,fg73r154],[260,23055062160,2879820060,1790956700,46200098420,18772557960,11496285320,11462747180,13392109860,33134840740,-14415470095,1916043220,9154501500,225727176,10410260720,91528409,10432951640]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r27,fg73r156,fg73r141,fg73r103,fg73r104,fg73r148,fg73r125,fg73r157,fg73r149,fg73r109,fg73r127,fg73r166,fg73r161],[4,354693264,44304924,27553180,95714608,229961464,526334792,288808584,176865928,79476680,382382416,648675812,-221776463,29477588,346870944,128887388,1986917]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r141,fg73r103,fg73r104,fg73r125,fg73r117,fg73r118,fg73r145,fg73r109,fg73r127,fg73r163,fg73r166,fg73r171,fg73r154],[80,7093865280,886098480,551063600,14537273040,5776171680,3537318560,4090250880,3557397440,10758587360,-4435529260,589551760,3380021440,81524196,3545131420,13075487,2968745360]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r27,fg73r156,fg73r141,fg73r103,fg73r104,fg73r148,fg73r125,fg73r157,fg73r149,fg73r109,fg73r127,fg73r166,fg73r162],[8,709386528,88609848,55106360,509335936,459922928,1052669584,577617168,353731856,79476680,764764832,1456304984,-443552926,58955176,693741888,98821416,1986917]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r102,fg73r9,fg73r27,fg73r103,fg73r104,fg73r114,fg73r115,fg73r117,fg73r118,fg73r145,fg73r109,fg73r163,fg73r172],[4,354693264,44304924,27553180,178758526,366113636,441562648,288808584,176865928,35511472,764764832,764764832,171815732,-221776463,29477588,11921502,357645060]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r27,fg73r103,fg73r104,fg73r114,fg73r125,fg73r132,fg73r117,fg73r118,fg73r144,fg73r145,fg73r109,fg73r152,fg73r173],[4,354693264,44304924,27553180,569118236,288808584,176865928,641318,34870154,229961464,347512262,537865364,230025468,-221776463,29477588,178822530,11921502]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r155,fg73r27,fg73r141,fg73r103,fg73r104,fg73r125,fg73r118,fg73r145,fg73r109,fg73r127,fg73r174,fg73r164,fg73r154],[80,7093865280,886098480,551063600,6364997025,5529810860,14956553600,5776171680,3537318560,7647648320,19188324520,-4435529260,589551760,6937418880,27686611,210743429,4322363170]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r155,fg73r27,fg73r141,fg73r103,fg73r104,fg73r148,fg73r125,fg73r132,fg73r157,fg73r149,fg73r109,fg73r127,fg73r158],[4,354693264,44304924,27553180,776625856,811004728,287904752,288808584,176865928,119215020,382382416,229961464,1125535892,-221776463,29477588,346870944,11921502]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r27,fg73r141,fg73r103,fg73r104,fg73r125,fg73r117,fg73r118,fg73r145,fg73r109,fg73r127,fg73r175,fg73r167,fg73r154],[40,3546932640,443049240,275531800,2030046000,6515123260,2888085840,1768659280,1030102440,2793721720,5379293680,-2217764630,294775880,674987720,27686611,91528409,1745882420]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r155,fg73r141,fg73r103,fg73r104,fg73r148,fg73r125,fg73r132,fg73r157,fg73r149,fg73r109,fg73r127,fg73r168,fg73r159],[100,8867331600,1107623100,688829500,97674280,13636942840,7220214600,4421648200,3458948540,9559560400,5270463560,15259749220,-5544411575,736939700,8671773600,23928652,274108898]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r27,fg73r156,fg73r141,fg73r103,fg73r104,fg73r125,fg73r118,fg73r144,fg73r145,fg73r109,fg73r127,fg73r174,fg73r169],[44,3901625904,487354164,303084980,2378326304,2171931044,5789682712,3176894424,1945525208,4206206576,7976989270,112164822,-2439541093,324253468,3815580384,35764506,95372016]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r141,fg73r103,fg73r104,fg73r176,fg73r125,fg73r117,fg73r118,fg73r145,fg73r109,fg73r127,fg73r174,fg73r170,fg73r154],[500,44336658000,5538115500,3444147500,78202970580,36101073000,22108241000,14116098320,21349199420,26448602580,63026302420,-27722057875,3684698500,16910265420,225727176,210743429,26487911240]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r27,fg73r156,fg73r141,fg73r103,fg73r104,fg73r148,fg73r125,fg73r132,fg73r157,fg73r149,fg73r109,fg73r127,fg73r161],[4,354693264,44304924,27553180,95714608,101074076,526334792,288808584,176865928,79476680,382382416,128887388,648675812,-221776463,29477588,346870944,1986917]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r141,fg73r103,fg73r104,fg73r176,fg73r125,fg73r117,fg73r118,fg73r145,fg73r109,fg73r127,fg73r174,fg73r171,fg73r154],[80,7093865280,886098480,551063600,12810758300,5776171680,3537318560,2479045780,4090250880,3557397440,10758587360,-4435529260,589551760,3380021440,43897644,16211033,4160252840]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r27,fg73r156,fg73r141,fg73r103,fg73r104,fg73r148,fg73r125,fg73r132,fg73r157,fg73r149,fg73r109,fg73r127,fg73r162],[8,709386528,88609848,55106360,509335936,361101512,1052669584,577617168,353731856,79476680,764764832,98821416,1456304984,-443552926,58955176,693741888,1986917]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r155,fg73r27,fg73r141,fg73r103,fg73r104,fg73r125,fg73r118,fg73r145,fg73r109,fg73r127,fg73r177,fg73r164,fg73r154],[60,5320398960,664573860,413297700,4185407285,3732058980,11771147420,4332128760,2652988920,5735736240,14114377280,-3326646945,442163820,5203064160,27686611,151135919,3449421960]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r27,fg73r141,fg73r103,fg73r104,fg73r125,fg73r117,fg73r118,fg73r145,fg73r109,fg73r127,fg73r177,fg73r167,fg73r154],[60,5320398960,664573860,413297700,4429399550,9911117945,4332128760,2652988920,852988385,4882747855,8068940520,-3326646945,442163820,320316305,27686611,151135919,3449421960]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r27,fg73r156,fg73r141,fg73r103,fg73r104,fg73r125,fg73r118,fg73r144,fg73r145,fg73r109,fg73r127,fg73r177,fg73r169],[20,1773466320,221524620,137765900,1389932690,1149807320,2631673960,1444042920,884329640,1911912080,3699058885,140395275,-1108882315,147387940,1734354720,17882253,41725257]⟩]
private theorem fg73k11:FQ.allOk 16 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r141,fg73r103,fg73r104,fg73r176,fg73r125,fg73r117,fg73r118,fg73r145,fg73r109,fg73r127,fg73r177,fg73r170,fg73r154],[380,33695860080,4208967780,2617552100,61510947660,27436815480,16802263160,12263179520,16405973300,19920356220,48080571580,-21068763985,2800370860,13032383460,225727176,151135919,21846339080]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r141,fg73r103,fg73r104,fg73r176,fg73r125,fg73r117,fg73r118,fg73r145,fg73r109,fg73r127,fg73r177,fg73r171,fg73r154],[800,70938652800,8860984800,5510636000,133155812060,57761716800,35373185600,28521757540,40902508800,35573974400,107585873600,-44355292600,5895517600,33800214400,570669372,151135919,45992292800]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r141,fg73r103,fg73r142,fg73r176,fg73r178,fg73r132,fg73r117,fg73r118,fg73r143,fg73r144,fg73r145,fg73r123,fg73r124],[12,1064079792,132914772,82659540,204691214,866425752,58212210,533061970,4438934,1572335800,1173780852,187448968,58212210,1891746488,-468498089,530597784,88432764]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r136,fg73r141,fg73r103,fg73r104,fg73r142,fg73r176,fg73r178,fg73r132,fg73r117,fg73r118,fg73r143,fg73r144,fg73r179,fg73r124],[12,1064079792,132914772,82659540,204691214,866425752,530597784,58212210,533061970,4438934,1572335800,1173780852,187448968,58212210,1891746488,468498089,88432764]⟩,⟨[fg73r99,fg73r100,fg73r101,fg73r102,fg73r9,fg73r103,fg73r104,fg73r107,fg73r126,fg73r108,fg73r109,fg73r110,fg73r146,fg73r180,fg73r181,fg73r111,fg73r182],[1,88673316,11076231,191956707,85567658,72202146,44216482,460206503,29803755,6888295,7369397,357899620,5960751,328622805,29803755,71976188,14965136]⟩,⟨[fg73r183,fg73r108,fg73r184,fg73r9,fg73r156,fg73r103,fg73r120,fg73r105,fg73r114,fg73r137,fg73r107,fg73r185,fg73r123,fg73r186,fg73r187,fg73r188],[1,11076231,6888295,235175317,50415534,72202146,44216482,5960751,8877868,88629765,102561443,88673316,295550967,218854321,7369397,191191208]⟩,⟨[fg73r183,fg73r108,fg73r184,fg73r9,fg73r103,fg73r189,fg73r120,fg73r105,fg73r106,fg73r125,fg73r137,fg73r185,fg73r123,fg73r186,fg73r190,fg73r191,fg73r188],[12,132914772,82659540,2217117396,456179980,410245772,530597784,71529012,2053665164,106534416,27560500,1064079792,4367103148,2626251852,102561443,88432764,2704540268]⟩,⟨[fg73r183,fg73r184,fg73r9,fg73r103,fg73r189,fg73r120,fg73r105,fg73r106,fg73r125,fg73r185,fg73r123,fg73r186,fg73r192,fg73r193,fg73r194,fg73r121,fg73r191],[12,82659540,4949218164,456179980,410245772,530597784,71529012,2081225664,106534416,1064079792,1635002380,2653812352,2676979768,27560500,-102561443,132914772,88432764]⟩,⟨[fg73r183,fg73r100,fg73r9,fg73r103,fg73r189,fg73r120,fg73r105,fg73r114,fg73r115,fg73r195,fg73r186,fg73r196,fg73r197,fg73r198,fg73r199,fg73r200,fg73r201],[6,532039896,1115448823,228089990,205122886,265298892,35764506,53267208,1543612770,1345380009,1313125926,-205122886,6890125,1053028590,66457386,41329770,44216382]⟩,⟨[fg73r183,fg73r100,fg73r108,fg73r155,fg73r9,fg73r103,fg73r189,fg73r120,fg73r105,fg73r186,fg73r198,fg73r202,fg73r122,fg73r203,fg73r204,fg73r130,fg73r205],[12,1064079792,132914772,2676979768,4949218164,456179980,410245772,530597784,71529012,2653812352,2106057180,-102561443,82659540,88432764,2704540268,2081225664,106534416]⟩]
private theorem fg73k12:FQ.allOk 16 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r183,fg73r108,fg73r184,fg73r155,fg73r9,fg73r27,fg73r206,fg73r32,fg73r207,fg73r120,fg73r105,fg73r114,fg73r208,fg73r185,fg73r123,fg73r209,fg73r210,fg73r211],[60,664573860,413297700,13131259260,5644308156,1372923472,4289796644,423640368,4755769128,2652988920,357645060,532672080,3823824160,5320398960,11017354668,839462919,442163820,8113620804]⟩,⟨[fg73r183,fg73r108,fg73r184,fg73r155,fg73r9,fg73r27,fg73r206,fg73r32,fg73r207,fg73r120,fg73r105,fg73r114,fg73r208,fg73r185,fg73r123,fg73r212,fg73r191,fg73r211],[60,664573860,413297700,13131259260,5644308156,1372923472,4289796644,423640368,4755769128,2652988920,357645060,532672080,3823824160,5320398960,11017354668,839462919,442163820,8113620804]⟩,⟨[fg73r183,fg73r108,fg73r184,fg73r9,fg73r103,fg73r120,fg73r213,fg73r106,fg73r125,fg73r137,fg73r214,fg73r185,fg73r186,fg73r192,fg73r193,fg73r215,fg73r216,fg73r191],[4,44304924,27553180,1520826636,288808584,176865928,23843004,435784708,35511472,186428168,23843004,354693264,1221327308,347325796,322067020,696361820,150247451,29477588]⟩,⟨[fg73r183,fg73r100,fg73r9,fg73r103,fg73r189,fg73r120,fg73r105,fg73r106,fg73r125,fg73r137,fg73r123,fg73r186,fg73r196,fg73r121,fg73r217,fg73r218,fg73r203,fg73r219],[6,532039896,1108558698,228089990,205122886,265298892,35764506,1026832582,53267208,13780250,1651511678,1313125926,-205122886,66457386,41329770,676135067,44216382,676135067]⟩,⟨[fg73r183,fg73r100,fg73r9,fg73r103,fg73r189,fg73r120,fg73r105,fg73r106,fg73r125,fg73r137,fg73r123,fg73r186,fg73r196,fg73r220,fg73r221,fg73r122,fg73r222,fg73r219],[6,532039896,1108558698,228089990,205122886,265298892,35764506,1026832582,53267208,13780250,1651511678,1313125926,-205122886,676135067,66457386,41329770,44216382,676135067]⟩,⟨[fg73r183,fg73r100,fg73r9,fg73r103,fg73r189,fg73r120,fg73r105,fg73r106,fg73r125,fg73r137,fg73r123,fg73r186,fg73r196,fg73r223,fg73r221,fg73r224,fg73r225,fg73r219],[6,532039896,1108558698,228089990,205122886,265298892,35764506,1026832582,53267208,13780250,1651511678,1313125926,-205122886,676135067,66457386,41329770,44216382,676135067]⟩,⟨[fg73r183,fg73r9,fg73r103,fg73r189,fg73r120,fg73r105,fg73r106,fg73r125,fg73r137,fg73r185,fg73r186,fg73r196,fg73r226,fg73r227,fg73r228,fg73r229,fg73r219,fg73r230],[6,1108558698,228089990,205122886,265298892,35764506,1026832582,53267208,13780250,532039896,1313125926,-205122886,66457386,41329770,263890986,44216382,676135067,479915147]⟩,⟨[fg73r183,fg73r9,fg73r103,fg73r189,fg73r120,fg73r105,fg73r114,fg73r115,fg73r195,fg73r186,fg73r196,fg73r197,fg73r227,fg73r228,fg73r229,fg73r231,fg73r232,fg73r233],[6,1115448823,228089990,205122886,265298892,35764506,53267208,1543612770,1345380009,1313125926,-205122886,6890125,41329770,263890986,44216382,66457386,129762534,-532039896]⟩,⟨[fg73r183,fg73r9,fg73r103,fg73r189,fg73r120,fg73r105,fg73r114,fg73r115,fg73r195,fg73r186,fg73r196,fg73r197,fg73r227,fg73r229,fg73r231,fg73r232,fg73r234,fg73r235],[6,1115448823,228089990,205122886,265298892,35764506,53267208,1543612770,1345380009,1313125926,-205122886,6890125,41329770,44216382,66457386,129762534,-86544354,177346632]⟩,⟨[fg73r183,fg73r155,fg73r9,fg73r103,fg73r189,fg73r120,fg73r105,fg73r114,fg73r125,fg73r116,fg73r185,fg73r186,fg73r196,fg73r227,fg73r229,fg73r219,fg73r231,fg73r236],[6,1078964816,1122338948,228089990,205122886,265298892,35764506,26066117,27201091,1092745066,268148910,1326906176,-205122886,41329770,44216382,129762534,66457386,263890986]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r27,fg73r32,fg73r189,fg73r120,fg73r105,fg73r114,fg73r214,fg73r123,fg73r186,fg73r237,fg73r238,fg73r239,fg73r194,fg73r121,fg73r191],[12,1064079792,82659540,9391466100,2820244144,719046744,530597784,71529012,106534416,764764832,2391095636,4110063428,1483811576,3129261236,-2248576408,793744831,132914772,88432764]⟩,⟨[fg73r183,fg73r100,fg73r108,fg73r184,fg73r155,fg73r9,fg73r27,fg73r32,fg73r189,fg73r120,fg73r105,fg73r114,fg73r214,fg73r123,fg73r237,fg73r239,fg73r240,fg73r222],[60,5320398960,664573860,413297700,17421055904,1354511512,1372923472,4713437012,465972484,2652988920,357645060,532672080,3823824160,5696955708,4289796644,-8113620804,839462919,442163820]⟩,⟨[fg73r183,fg73r100,fg73r155,fg73r9,fg73r27,fg73r32,fg73r189,fg73r120,fg73r105,fg73r114,fg73r214,fg73r123,fg73r237,fg73r239,fg73r241,fg73r121,fg73r217,fg73r242],[60,5320398960,17421055904,1354511512,1372923472,4713437012,465972484,2652988920,357645060,532672080,3823824160,5696955708,4289796644,-8113620804,839462919,664573860,413297700,442163820]⟩,⟨[fg73r183,fg73r100,fg73r108,fg73r27,fg73r32,fg73r189,fg73r120,fg73r105,fg73r114,fg73r115,fg73r214,fg73r123,fg73r186,fg73r239,fg73r202,fg73r122,fg73r203,fg73r243],[8,709386528,88609848,3131716164,369411506,947028674,353731856,47686008,71022944,4532253770,2020594478,2637150836,186203950,-2020594478,268391451,55106360,58955176,1564630618]⟩,⟨[fg73r183,fg73r100,fg73r108,fg73r155,fg73r9,fg73r103,fg73r120,fg73r105,fg73r114,fg73r186,fg73r239,fg73r198,fg73r202,fg73r122,fg73r203,fg73r204,fg73r130,fg73r244],[4,354693264,44304924,1029075180,2470230932,288808584,176865928,23843004,35511472,1431598480,410245772,1522510604,-102561443,27553180,29477588,1585256376,764764832,410245772]⟩,⟨[fg73r183,fg73r100,fg73r108,fg73r155,fg73r9,fg73r32,fg73r189,fg73r120,fg73r105,fg73r114,fg73r123,fg73r186,fg73r239,fg73r202,fg73r122,fg73r203,fg73r130,fg73r245],[20,1773466320,221524620,3560119524,2698402948,141213456,1585256376,884329640,119215020,177557360,1898985236,816966896,-2704540268,279820973,137765900,147387940,3823824160,2704540268]⟩,⟨[fg73r183,fg73r100,fg73r108,fg73r102,fg73r27,fg73r156,fg73r32,fg73r189,fg73r120,fg73r114,fg73r213,fg73r123,fg73r239,fg73r202,fg73r122,fg73r203,fg73r130,fg73r246],[4,354693264,44304924,4748250288,4255562992,84210904,1817867880,2106676464,176865928,35511472,23843004,4897805508,-2799912284,903090781,27553180,29477588,764764832,2823755288]⟩,⟨[fg73r183,fg73r100,fg73r108,fg73r155,fg73r9,fg73r32,fg73r189,fg73r120,fg73r105,fg73r106,fg73r137,fg73r123,fg73r239,fg73r202,fg73r122,fg73r203,fg73r135,fg73r247],[20,1773466320,221524620,4377086420,1881436052,141213456,1585256376,884329640,119215020,3006857264,816966896,1898985236,-2704540268,279820973,137765900,147387940,177557360,2704540268]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r9,fg73r103,fg73r120,fg73r239,fg73r198,fg73r248,fg73r121,fg73r191,fg73r249,fg73r250,fg73r251,fg73r252,fg73r110,fg73r130,fg73r253],[4,354693264,27553180,2183096644,288808584,176865928,1840826012,4383671084,-340991483,44304924,29477588,23843004,994632304,59860544,4964189080,1431598480,646055880,1721610992]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r103,fg73r120,fg73r254,fg73r255,fg73r198,fg73r256,fg73r121,fg73r191,fg73r257,fg73r250,fg73r251,fg73r252,fg73r110,fg73r130,fg73r258],[12,1064079792,82659540,866425752,530597784,2183096644,5522478036,4418626676,-1022974449,132914772,88432764,71529012,5166993556,179581632,3977084020,4294795440,1938167640,1384456956]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r120,fg73r254,fg73r255,fg73r198,fg73r256,fg73r121,fg73r191,fg73r257,fg73r250,fg73r252,fg73r110,fg73r130,fg73r259,fg73r260,fg73r13],[84,7448558544,578616780,3714184488,53317459924,173710308732,148893178028,-29669648223,930403404,619029348,2751585792,85459151848,74003355400,30063568080,9065408064,10260602256,2250882708,6064980264]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r103,fg73r120,fg73r254,fg73r255,fg73r198,fg73r256,fg73r121,fg73r191,fg73r257,fg73r250,fg73r252,fg73r110,fg73r130,fg73r259,fg73r261],[12,1064079792,82659540,2250882708,530597784,1721610992,5522478036,6264569284,-1022974449,132914772,88432764,71529012,4705507904,6284512280,4294795440,1938167640,179581632,1384456956]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r120,fg73r213,fg73r262,fg73r239,fg73r198,fg73r248,fg73r121,fg73r191,fg73r250,fg73r263,fg73r252,fg73r110,fg73r130,fg73r264,fg73r13],[252,22345675632,1735850340,11142553464,1375792896,13659735164,42354998388,74298256900,-9212956701,2791210212,1857088044,70186816952,2237222736,115615415576,90190704240,43705738944,126316356,18194940792]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r103,fg73r120,fg73r254,fg73r255,fg73r198,fg73r256,fg73r121,fg73r191,fg73r250,fg73r263,fg73r252,fg73r110,fg73r130,fg73r264,fg73r261],[12,1064079792,82659540,2751585792,530597784,410245772,1230737316,2926548724,-307684329,132914772,88432764,3036497624,106534416,5330792120,4294795440,2081225664,71529012,1885160040]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r103,fg73r120,fg73r213,fg73r262,fg73r239,fg73r198,fg73r248,fg73r121,fg73r191,fg73r250,fg73r252,fg73r110,fg73r130,fg73r265,fg73r266],[12,1064079792,82659540,866425752,530597784,71529012,299499328,970026996,2848113860,-170977737,132914772,88432764,2997280192,5148516664,4294795440,2294294496,106534416,1119058464]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r103,fg73r120,fg73r213,fg73r186,fg73r239,fg73r267,fg73r198,fg73r248,fg73r121,fg73r191,fg73r249,fg73r130,fg73r268,fg73r98,fg73r269],[812,72002732592,5593295540,58628142552,35903783384,30635991116,290614491440,84679860916,14112460936,368319434756,45869319517,8993899572,5983950364,10808773960,47159521296,36604635264,36026267024,944196057112]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r27,fg73r103,fg73r120,fg73r213,fg73r186,fg73r239,fg73r267,fg73r198,fg73r248,fg73r121,fg73r191,fg73r249,fg73r270,fg73r130,fg73r271],[8,709386528,55106360,8043493940,577617168,353731856,29930272,10906690900,118708952,2581678540,11968170184,-3138066461,88609848,58955176,17755736,3873790300,1351972304,10782102684]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r27,fg73r103,fg73r120,fg73r213,fg73r186,fg73r239,fg73r198,fg73r248,fg73r121,fg73r191,fg73r249,fg73r270,fg73r130,fg73r268,fg73r269],[128,11350184448,881701760,2193654580,9241874688,5659709696,3060562892,48004805940,4481021772,31426653464,3360766329,1417757568,943282816,284091776,15510431080,21631556864,2581678540,62419104196]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r27,fg73r103,fg73r120,fg73r186,fg73r239,fg73r267,fg73r198,fg73r248,fg73r121,fg73r191,fg73r249,fg73r270,fg73r130,fg73r272,fg73r271],[8,709386528,55106360,9510077268,577617168,353731856,12373274228,88778680,3060562892,13823847048,-3759119605,88609848,58955176,17755736,4412535196,1351972304,29930272,13505757436]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r155,fg73r9,fg73r103,fg73r120,fg73r213,fg73r186,fg73r239,fg73r198,fg73r248,fg73r121,fg73r191,fg73r249,fg73r270,fg73r130,fg73r269],[4,354693264,27553180,149229160,2432449380,288808584,176865928,14965136,1431598480,59354476,820728012,44515857,44304924,29477588,8877868,646055880,675986152,1063145008]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r27,fg73r103,fg73r120,fg73r213,fg73r106,fg73r186,fg73r239,fg73r267,fg73r198,fg73r248,fg73r121,fg73r191,fg73r249,fg73r271,fg73r273],[6,532039896,41329770,1190382580,433212876,265298892,22447704,1013979228,3337780300,89031714,967811330,5102337338,-1142990377,66457386,44216382,13316802,3244339138,1936895150]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r9,fg73r103,fg73r120,fg73r213,fg73r137,fg73r239,fg73r198,fg73r248,fg73r121,fg73r191,fg73r249,fg73r180,fg73r269,fg73r273,fg73r274],[4,354693264,27553180,1000850900,288808584,176865928,14965136,1431598480,59354476,820728012,44515857,44304924,29477588,8877868,755612328,1063145008,1580827640,934771760]⟩]
private theorem fg73k13:FQ.allOk 17 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r183,fg73r100,fg73r184,fg73r155,fg73r9,fg73r103,fg73r120,fg73r213,fg73r137,fg73r239,fg73r198,fg73r248,fg73r121,fg73r191,fg73r249,fg73r180,fg73r269,fg73r275],[4,354693264,27553180,1580827640,1000850900,288808584,176865928,14965136,1431598480,59354476,820728012,44515857,44304924,29477588,8877868,755612328,1063145008,646055880]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r103,fg73r120,fg73r125,fg73r239,fg73r198,fg73r248,fg73r121,fg73r191,fg73r127,fg73r276,fg73r277,fg73r278,fg73r250,fg73r252,fg73r110],[4,354693264,27553180,288808584,176865928,382382416,503160436,1708339932,-221776463,44304924,29477588,346870944,114980732,268964684,11921502,1298365920,2208646128,1162633796]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r155,fg73r9,fg73r103,fg73r120,fg73r125,fg73r239,fg73r198,fg73r248,fg73r121,fg73r191,fg73r127,fg73r278,fg73r270,fg73r110,fg73r244],[4,354693264,27553180,2937533740,537929368,288808584,176865928,382382416,887105852,2476230764,-221776463,44304924,29477588,346870944,11921502,2062116456,1431598480,767890832]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r155,fg73r9,fg73r103,fg73r120,fg73r125,fg73r239,fg73r198,fg73r248,fg73r121,fg73r191,fg73r127,fg73r276,fg73r110,fg73r245,fg73r279],[4,354693264,27553180,188045132,537929368,288808584,176865928,382382416,199733700,1101486460,-221776463,44304924,29477588,346870944,687372152,1431598480,606853472,11921502]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r9,fg73r103,fg73r120,fg73r125,fg73r239,fg73r198,fg73r248,fg73r121,fg73r191,fg73r127,fg73r276,fg73r270,fg73r110,fg73r246,fg73r280],[4,354693264,27553180,1472430752,288808584,176865928,382382416,503160436,1708339932,-221776463,44304924,29477588,346870944,851196108,910280208,1898849172,228820652,11921502]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r9,fg73r103,fg73r120,fg73r114,fg73r186,fg73r239,fg73r198,fg73r248,fg73r121,fg73r191,fg73r278,fg73r270,fg73r55,fg73r281,fg73r130],[4,354693264,27553180,3475463108,288808584,176865928,35511472,2937533740,887105852,2476230764,-221776463,44304924,29477588,11921502,2062116456,-1505935260,767890832,764764832]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r9,fg73r206,fg73r103,fg73r120,fg73r125,fg73r123,fg73r255,fg73r256,fg73r121,fg73r191,fg73r127,fg73r282,fg73r283,fg73r110,fg73r269],[16,1418773056,110212720,5653386608,177252300,1155234336,707463712,1529529664,94377336,-1451226788,800515339,177219696,117910352,1387483776,797114408,47686008,7477228488,6750484764]⟩,⟨[fg73r183,fg73r100,fg73r184,fg73r155,fg73r27,fg73r103,fg73r120,fg73r125,fg73r186,fg73r254,fg73r255,fg73r198,fg73r256,fg73r121,fg73r191,fg73r127,fg73r284,fg73r285],[4,354693264,27553180,1043881220,804752728,288808584,176865928,382382416,2236351208,924760192,2367160804,1737299900,-340991483,44304924,29477588,346870944,526334792,23843004]⟩,⟨[fg73r183,fg73r100,fg73r108,fg73r184,fg73r155,fg73r206,fg73r103,fg73r120,fg73r114,fg73r286,fg73r208,fg73r186,fg73r254,fg73r255,fg73r287,fg73r198,fg73r288,fg73r191],[12,1064079792,132914772,82659540,1534162392,120088560,866425752,530597784,106534416,71529012,764764832,2003911856,840293384,1707555772,381529688,2159995188,450742353,88432764]⟩,⟨[fg73r183,fg73r100,fg73r108,fg73r184,fg73r155,fg73r206,fg73r103,fg73r120,fg73r114,fg73r286,fg73r208,fg73r186,fg73r254,fg73r255,fg73r287,fg73r198,fg73r191,fg73r289],[12,1064079792,132914772,82659540,1534162392,120088560,866425752,530597784,106534416,71529012,764764832,2003911856,840293384,1707555772,381529688,2159995188,88432764,450742353]⟩,⟨[fg73r183,fg73r108,fg73r184,fg73r155,fg73r9,fg73r206,fg73r32,fg73r120,fg73r105,fg73r114,fg73r208,fg73r186,fg73r254,fg73r290,fg73r255,fg73r291,fg73r233,fg73r292],[12,132914772,82659540,2452885507,1749941533,74698087,364311564,530597784,71529012,106534416,764764832,1068555976,279820973,615368658,-615368658,-1308043820,-1064079792,88432764]⟩,⟨[fg73r183,fg73r108,fg73r184,fg73r155,fg73r9,fg73r206,fg73r32,fg73r120,fg73r105,fg73r114,fg73r208,fg73r186,fg73r254,fg73r290,fg73r255,fg73r234,fg73r235,fg73r292],[12,132914772,82659540,2452885507,1749941533,74698087,364311564,530597784,71529012,106534416,764764832,1068555976,279820973,615368658,-615368658,-953350556,354693264,88432764]⟩,⟨[fg73r183,fg73r108,fg73r184,fg73r155,fg73r9,fg73r32,fg73r120,fg73r105,fg73r114,fg73r115,fg73r208,fg73r186,fg73r254,fg73r290,fg73r255,fg73r293,fg73r236,fg73r292],[12,132914772,82659540,2527583594,1675243446,364311564,530597784,71529012,106534416,224094261,839462919,993857889,279820973,615368658,-615368658,243964028,1064079792,88432764]⟩]
private theorem fg73k14:FQ.allOk 17 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r183,fg73r100,fg73r155,fg73r9,fg73r27,fg73r206,fg73r32,fg73r207,fg73r120,fg73r105,fg73r114,fg73r208,fg73r123,fg73r294,fg73r121,fg73r217,fg73r295,fg73r203,fg73r296],[60,5320398960,13131259260,5644308156,1372923472,4289796644,423640368,4755769128,2652988920,357645060,532672080,3823824160,5696955708,3357851676,664573860,413297700,2028405201,442163820,2028405201]⟩,⟨[fg73r183,fg73r100,fg73r155,fg73r9,fg73r27,fg73r206,fg73r32,fg73r207,fg73r120,fg73r105,fg73r114,fg73r208,fg73r123,fg73r294,fg73r297,fg73r221,fg73r122,fg73r222,fg73r296],[60,5320398960,13131259260,5644308156,1372923472,4289796644,423640368,4755769128,2652988920,357645060,532672080,3823824160,5696955708,3357851676,2028405201,664573860,413297700,442163820,2028405201]⟩,⟨[fg73r183,fg73r100,fg73r155,fg73r9,fg73r27,fg73r206,fg73r32,fg73r207,fg73r120,fg73r105,fg73r114,fg73r208,fg73r123,fg73r294,fg73r298,fg73r221,fg73r224,fg73r225,fg73r296],[60,5320398960,13131259260,5644308156,1372923472,4289796644,423640368,4755769128,2652988920,357645060,532672080,3823824160,5696955708,3357851676,2028405201,664573860,413297700,442163820,2028405201]⟩,⟨[fg73r183,fg73r155,fg73r9,fg73r206,fg73r207,fg73r120,fg73r105,fg73r114,fg73r208,fg73r107,fg73r195,fg73r185,fg73r294,fg73r299,fg73r300,fg73r301,fg73r228,fg73r302,fg73r296],[13,2845106173,1220959873,947924264,938627898,574814266,77489763,115412284,752648376,108836386,59352095,1152753108,652793423,36383773,143991003,89547835,2272336443,95802161,425143160]⟩]
private theorem fg73k15:FQ.allOk 18 fg73c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashA256x68pb8f338b50f:Rules53 .a 256 ⟨331860259,259658113,-357899620,102561443,191191208,-293736650,0,0,88673316,512590971,5960751,8877868,-175504765,44216482,11076231,6888295,7369397⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 1 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 fg73k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 fg73k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 fg73k2 0 d1x1 d2x0)
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d4x0
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0 d4x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 16 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 17 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ez ezr erz hz.hw z0x0 z0x1 d1x2 d1x3
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 24 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x0
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 25 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 27 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 30 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 31 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x0
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k12 2 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.pay.floor re rb ez ezr erz az hz.hw z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.pay.floor re rb ez ezr erz az hz.hw z0x0 z0x1
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
    ·exact False.elim (FQ.f6 fg73k4 0 h.q.hv.1 ez kwz z0x0 d1x0)
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d3x3 d3x5 ve
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d2x1
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (FQ.f6 fg73k4 0 h.q.hv.1 ez kwz z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d0x0 d0x1 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (FQ.f6 fg73k4 0 h.q.hv.1 ez kwz z0x0 d3x0)
      ·rcases step53 T (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k12 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk z0x0 z0x1 z0x2 d0x1 d1x1 d2x0 d2x2 d3x0 d4x0
       ·rcases splitGap53 h.modT (by decide) (2) with d5x0|d5x0
        ·exact False.elim (FQ.f2 fg73k1 0 um d4x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 fg73k9 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk z0x1 z0x2 d0x1 d3x0 d5x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos um ut uv uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos um ut uv uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k12 5 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 uv uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k12 6 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k12 7 ζ h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos um ut cm hg ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 2 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k15 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 3 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos um ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k15 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 4 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k15 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 5 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k12 8 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k15 3 ζ h.q.he.1 h.q.hi h.q.ha h.so h.cz h.pay.pos h.pay.pole.1 av uk ur cm hk hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 6 ζ h.q.hi h.bi h.so h.cz h.pay.pos um ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 7 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 8 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 9 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm ie hk xmu y d0x0 d1x0 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 fg73k6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 fg73k6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 10 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 13 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 wax2 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exact False.elim (FQ.f2 fg73k1 1 d1x0 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k12 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ie g0x0 wax0 wax1 wax2 d0x0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 d1x0 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases splitGap53 h.modT (by decide) (87) with d3x0|d3x0
       ·rcases step53 r (170) with d4x0|d4x0
        ·exact False.elim (FQ.f6 fg73k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d4x0)
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 a (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 18 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 19 ζ h.q.hc h.q.hX h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
          ·exact False.elim (FQ.f6 fg73k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d6x2)
         ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d5x4)
       ·rcases step53 r (170) with d4x0|d4x0
        ·exact False.elim (FQ.f6 fg73k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d4x0)
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 T (355) with d7x0|d7x0
           ·rcases splitGap53 h.modT (by decide) (88) with d8x0|d8x0
            ·rcases step53 p (286) with d9x0|d9x0
             ·rcases step53 b (0) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 20 ζ h.q.hc h.q.hX h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d4x0 d5x0 d6x0 d8x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 21 ζ h.q.hc h.q.hX h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d4x0 d5x0 d6x0 d8x0 d10x0
             ·rcases step53 b (0) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 22 ζ h.q.hc h.q.hX h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d2x0 d3x0 d4x0 d5x0 d6x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 23 ζ h.q.hc h.q.hX h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d2x0 d3x0 d4x0 d5x0 d6x0 d9x0 d10x0
            ·exact False.elim (FQ.f2 fg73k1 2 un d7x0 d8x0)
           ·rcases step53 k (212) with d8x0|d8x0
            ·exact False.elim (FQ.f8 fg73k6 3 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 24 ζ h.q.hc h.q.hX h.bi h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d2x0 d4x0 d5x0 d6x0 d7x0 d8x0
          ·exact False.elim (FQ.f6 fg73k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d6x2)
         ·exact False.elim (FQ.f2 fg73k1 3 un d3x0 d5x4)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 p (304) with d4x0|d4x0
        ·rcases step53 T (340) with d5x0|d5x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact False.elim (FQ.f11 fg73k8 0 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d4x0 d5x0 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 25 ζ h.q.hc h.q.hX h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0 d5x0 d6x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 26 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 27 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d6x0
        ·rcases step53 k (213) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 28 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 29 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d5x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exact False.elim (FQ.f9 fg73k7 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d4x0 d5x0)
         ·rcases step53 r (172) with d6x0|d6x0
          ·exact False.elim (FQ.f7 fg73k5 0 h.q.hv.1 ya hg ie lm d2x0 d5x0 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 30 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d4x0 d6x0
        ·rcases step53 r (172) with d5x0|d5x0
         ·exact False.elim (FQ.f5 fg73k3 0 hg high.eq wax0 d3x2 d4x0 d5x0)
         ·rcases splitGap53 h.q.hp (by decide) (86) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 31 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 0 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0 d6x0
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·exact False.elim (FQ.f7 fg73k5 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 1 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0 d2x0 d3x0
       ·exact False.elim (FQ.f7 fg73k5 2 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact False.elim (FQ.f1 fg73k0 1 d0x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0 d3x1 d3x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 4 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 5 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact False.elim (FQ.f8 fg73k6 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 6 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0
     ·exact False.elim (FQ.f6 fg73k4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av ie lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 11 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av ie lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 12 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie lm la high.eq g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPay69PriceProofA6463N1

section ProofsFreshA6464
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 150000450 (.sub (.v 0) (.v 1))) (.mul 148511328 (.v 1))) (.mul (-149999900) (.v 2))) (.mul 68406235 (.v 3))) (.mul 56042090 (.sub (.v 4) (.v 5)))) (.mul (-124447726) (.v 6))) (.mul (-20755365) (.sub (.v 7) (.v 5)))) (.mul 1500000 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 13373600 (.v 11))) (.mul 652645 (.v 12))) (.mul 3549490 (.v 10))) (.mul 14958004 (.v 13))) (.mul 3488550 (.v 14))) (.mul 5381365 (.v 15))) (.mul 1285139 (.v 16))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr4:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr5:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def Bfr7:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr8:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr9:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr10:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def Bfr11:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr12:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr13:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def Bfr15:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def Bfr16:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def Bfr17:FQ.R:=.le (.k 64) (.v 17)
private noncomputable def Bfr18:FQ.R:=.le (.v 17) (.v 13)
private noncomputable def Bfr19:FQ.R:=.le (.mul (-6) (.v 17)) (.v 16)
private noncomputable def Bfr20:FQ.R:=.le (.neg (.v 17)) (.v 14)
private noncomputable def Bfr21:FQ.R:=.le (.mul (-2) (.v 17)) (.v 15)
private noncomputable def Bfr22:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr23:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr24:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr25:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def Bfr26:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 17)
private noncomputable def Bfr27:FQ.R:=.le (.mul (-4) (.v 17)) (.v 16)
private noncomputable def Bfr28:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 12)
private noncomputable def Bfr29:FQ.R:=.le (.v 8) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def Bfr30:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr31:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def Bfr32:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 12) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def Bfr33:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr34:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def Bfr35:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr36:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def Bfr37:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.v 8) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 12))
private noncomputable def Bfr39:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def Bfr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 8))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def Bfr41:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr42:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 8)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def Bfr43:FQ.R:=.le (.v 12) (.k 219)
private noncomputable def Bfr44:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def Bfr45:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def Bfr46:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr47:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr48:FQ.R:=.le (.v 8) (.k 2)
private noncomputable def Bfr49:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 12)
private noncomputable def Bfr50:FQ.R:=.le (.v 17) (.mul 16 (.k 4))
private noncomputable def Bfr51:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def Bfr52:FQ.R:=.le (.mul 16 (.add (.k 4) (.k 1))) (.v 17)
private noncomputable def Bfr53:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 8)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 12))
private noncomputable def Bfr54:FQ.R:=.le (.mul 2 (.v 17)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr55:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr56:FQ.R:=.le (.add (.add (.v 3) (.v 0)) (.v 1)) (.k 1)
private noncomputable def Bfr57:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 4)) (.v 0))
private noncomputable def Bfr58:FQ.R:=.le (.sub (.add (.v 2) (.v 4)) (.v 3)) (.mul 2 (.neg (.k 1)))
private noncomputable def Bfr59:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr60:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def Bfr61:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def Bfr62:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr63:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 17))
private noncomputable def Bfr64:FQ.R:=.le (.neg (.v 17)) (.v 15)
private noncomputable def Bfr65:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def Bfr66:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr67:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr68:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def Bfr69:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr70:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr71:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def Bfr72:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def Bfr73:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr74:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def Bfr75:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr76:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def Bfr77:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def Bfr78:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr79:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr80:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def Bfr81:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def Bfr82:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def Bfr83:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def Bfr84:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr85:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr86:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def Bfr87:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 17))
private noncomputable def Bfr88:FQ.R:=.le (.add (.mul (-6) (.v 17)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def Bfr89:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 150000450 (.sub (.v 0) (.v 1))) (.mul 148511328 (.v 1))) (.mul (-149999900) (.v 2))) (.mul 68406235 (.v 3))) (.mul 56042090 (.sub (.v 4) (.v 5)))) (.mul (-124447726) (.v 6))) (.mul (-20755365) (.sub (.v 7) (.v 5)))) (.mul 1500000 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 13373600 (.v 11))) (.mul 50 (.v 6))) (.mul 652645 (.v 12))) (.mul 3549490 (.v 10))) (.mul (-49375322) (.v 18))) (.mul 14958004 (.v 13))) (.mul 3488550 (.v 14))) (.mul 5381365 (.v 15))) (.mul 1285139 (.v 16))) (.k 0)
private noncomputable def Bfr90:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr91:FQ.R:=.le (.v 17) (.v 18)
private noncomputable def Bfr92:FQ.R:=.le (.sub (.mul 2 (.v 18)) (.v 0)) (.v 4)
private noncomputable def Bfr93:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def Bfr94:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def Bfr95:FQ.R:=.le (.add (.mul 2 (.v 18)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def Bfr96:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr97:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 17)
private noncomputable def Bfr98:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 17))
private noncomputable def Bfr99:FQ.R:=.le (.sub (.v 18) (.v 17)) (.v 11)
private noncomputable def Bfr100:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def Bfr101:FQ.R:=.le (.add (.v 17) (.v 6)) (.v 4)
private noncomputable def Bfr102:FQ.R:=.le (.v 18) (.v 4)
private noncomputable def Bfr103:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def Bfr104:FQ.R:=.le (.mul 3 (.v 17)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr105:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def Bfr106:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def Bfr107:FQ.R:=.le (.sub (.v 19) (.v 17)) (.v 14)
private noncomputable def Bfr108:FQ.R:=.le (.sub (.v 19) (.mul 2 (.v 17))) (.v 15)
private noncomputable def Bfr109:FQ.R:=.le (.v 19) (.v 17)
private noncomputable def Bfr110:FQ.R:=.le (.mul (-2) (.v 17)) (.v 16)
private noncomputable def Bfr111:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 18))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def Bfr112:FQ.R:=.le (.sub (.mul 4 (.v 18)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def Bfr113:FQ.R:=.le (.v 19) (.mul 2 (.v 17))
private noncomputable def Bfr114:FQ.R:=.le (.mul 2 (.v 17)) (.v 14)
private noncomputable def Bfr115:FQ.R:=.le (.mul 0 (.v 17)) (.v 16)
private noncomputable def Bfr116:FQ.R:=.le (.v 19) (.mul 3 (.v 17))
private noncomputable def Bfr117:FQ.R:=.le (.mul 7 (.v 17)) (.v 16)
private noncomputable def Bfr118:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr119:FQ.R:=.eq (.v 18) (.v 17)
private noncomputable def Bfr120:FQ.R:=.le (.mul 4 (.v 17)) (.v 14)
private noncomputable def Bfr121:FQ.R:=.le (.mul 3 (.v 17)) (.v 15)
private noncomputable def Bfr122:FQ.R:=.le (.mul 15 (.v 17)) (.v 16)
private noncomputable def Bfr123:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr124:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr125:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def Bfr126:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr127:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr128:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr129:FQ.R:=.le (.mul 2 (.v 17)) (.v 18)
private noncomputable def Bfr130:FQ.R:=.le (.add (.mul (-4) (.v 17)) (.mul 2 (.v 19))) (.v 16)
private noncomputable def Bfr131:FQ.R:=.le (.v 19) (.sub (.mul 4 (.v 18)) (.v 17))
private noncomputable def Bfr132:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def Bfr133:FQ.R:=.le (.mul 2 (.v 0)) (.v 1)
private noncomputable def Bfr134:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def Bfr135:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def Bfr136:FQ.R:=.le (.mul 4 (.v 18)) (.v 14)
private noncomputable def Bfr137:FQ.R:=.le (.mul 4 (.v 18)) (.v 19)
private noncomputable def Bfr138:FQ.R:=.eq (.v 11) (.v 18)
private noncomputable def Bfr139:FQ.R:=.eq (.v 18) (.mul 3 (.v 17))
private noncomputable def Bfr140:FQ.R:=.le (.mul 4 (.v 17)) (.v 11)
private noncomputable def Bfr141:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr142:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def Bfr143:FQ.R:=.le (.v 7) (.v 8)
private noncomputable def Bfr144:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr145:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 4))
private noncomputable def Bfr146:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.v 7))
private noncomputable def Bfr147:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.v 7))
private noncomputable def Bfr148:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def Bfr149:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 18)) (.v 8)) (.v 4))
private noncomputable def Bfr150:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 17))
private noncomputable def Bfr151:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 17))
private noncomputable def Bfr152:FQ.R:=.le (.mul 3 (.v 17)) (.v 16)
private noncomputable def Bfr153:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr154:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr155:FQ.R:=.le (.k 64) (.v 8)
private noncomputable def Bfr156:FQ.R:=.le (.v 8) (.v 9)
private noncomputable def Bfr157:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr158:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 7)) (.v 4))
private noncomputable def Bfr159:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.v 8))
private noncomputable def Bfr160:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 10))
private noncomputable def Bfr161:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 17))
private noncomputable def Bfr162:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def Bfr163:FQ.R:=.le (.mul 4 (.add (.k 10) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr164:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr165:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 22))
private noncomputable def Bfr166:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def Bfr167:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr168:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 11))
private noncomputable def Bfr169:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul 2 (.k 65))
private noncomputable def Bfr170:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr171:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr172:FQ.R:=.le (.mul 2 (.add (.k 65) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def Bfr173:FQ.R:=.le (.sub (.sub (.v 4) (.v 9)) (.v 5)) (.mul 2 (.neg (.k 12)))
private noncomputable def Bfr174:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 9))) (.v 5)) (.mul 2 (.k 2))
private noncomputable def Bfr175:FQ.R:=.le (.sub (.sub (.v 4) (.v 18)) (.v 6)) (.mul 2 (.neg (.k 12)))
private noncomputable def Bfr176:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 18))) (.v 6))
private noncomputable def Bfr177:FQ.R:=.le (.mul 2 (.add (.neg (.k 12)) (.k 1))) (.sub (.sub (.v 4) (.v 18)) (.v 6))
private noncomputable def Bfr178:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 18)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def Bfr179:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 17))
private noncomputable def Bfr180:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr181:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr182:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr183:FQ.R:=.eq (.v 8) (.v 7)
private noncomputable def Bfr184:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.v 7))
private noncomputable def Bfr185:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.v 4)) (.v 6))
private noncomputable def Bfr186:FQ.R:=.le (.sub (.sub (.v 3) (.v 8)) (.v 4)) (.mul 2 (.neg (.k 12)))
private noncomputable def Bfr187:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 14))
private noncomputable def Bfr188:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def Bfr189:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def Bfr190:FQ.R:=.le (.mul 4 (.add (.k 14) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr191:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 12))
private noncomputable def Bfr192:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def Bfr193:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr194:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr195:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr196:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def Bfr197:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr198:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 4)) (.v 1))
private noncomputable def Bfr199:FQ.R:=.eq (.v 6) (.v 5)
private noncomputable def Bfr200:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 6 (.v 5))
private noncomputable def Bfr201:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 1)) (.v 3)) (.v 2)) (.v 4))
private noncomputable def Bfr202:FQ.R:=.le (.mul 4 (.add (.k 12) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def Bfr203:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 79))
private noncomputable def Bfr204:FQ.R:=.eq (.v 5) (.v 4)
private noncomputable def Bfr205:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 6 (.v 4))
private noncomputable def Bfr206:FQ.R:=.le (.sub (.sub (.v 1) (.v 5)) (.v 2)) (.mul 2 (.neg (.k 12)))
private noncomputable def Bfr207:FQ.R:=.le (.mul 2 (.add (.k 79) (.k 1))) (.sub (.add (.v 0) (.v 3)) (.v 2))
private noncomputable def Bfr208:FQ.R:=.le (.v 4) (.mul 16 (.k 4))
private noncomputable def Bfr209:FQ.R:=.le (.v 12) (.k 213)
private noncomputable def Bfr210:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 8)) (.mul 3 (.v 6))) (.mul 2 (.k 1))
private noncomputable def Bfr211:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 12)
private noncomputable def Bfr212:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 8)) (.mul 3 (.v 6)))
private noncomputable def Bfr213:FQ.R:=.le (.v 17) (.mul 16 (.k 5))
private noncomputable def Bfr214:FQ.R:=.le (.mul 16 (.add (.k 5) (.k 1))) (.v 17)
private noncomputable def Bfr215:FQ.R:=.le (.mul 4 (.add (.k 12) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr216:FQ.R:=.le (.v 12) (.k 194)
private noncomputable def Bfr217:FQ.R:=.le (.add (.k 194) (.k 1)) (.v 12)
private noncomputable def Bfr218:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def Bfr219:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr220:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def Bfr221:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 9)) (.v 6)) (.v 3))
private noncomputable def Bfr222:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.v 8))
private noncomputable def Bfr223:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 6)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr224:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 7))
private noncomputable def Bfr225:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 2)
private noncomputable def Bfr226:FQ.R:=.le (.sub (.add (.v 2) (.v 5)) (.v 4)) (.mul 2 (.k 69))
private noncomputable def Bfr227:FQ.R:=.le (.v 7) (.k 194)
private noncomputable def Bfr228:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def Bfr229:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul 2 (.k 69))
private noncomputable def Bfr230:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def Bfr231:FQ.R:=.le (.mul 2 (.add (.k 69) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def Bfr232:FQ.R:=.le (.mul 16 (.add (.k 4) (.k 1))) (.v 7)
private noncomputable def Bfr233:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 17))
private noncomputable def Bfr234:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 18)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr235:FQ.R:=.le (.mul 4 (.add (.k 17) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr236:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 27))
private noncomputable def Bfr237:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr238:FQ.R:=.le (.mul 2 (.add (.k 27) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr239:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 14))
private noncomputable def Bfr240:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def Bfr241:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def Bfr242:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def Bfr243:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def Bfr244:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def Bfr245:FQ.R:=.le (.mul 2 (.add (.k 27) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr246:FQ.R:=.le (.mul 4 (.add (.k 14) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def Bfr247:FQ.R:=.le (.v 4) (.mul 16 (.k 5))
private noncomputable def Bfr248:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 16))
private noncomputable def Bfr249:FQ.R:=.le (.add (.sub (.sub (.v 5) (.mul 2 (.v 3))) (.v 6)) (.mul 3 (.v 4))) (.mul 2 (.k 1))
private noncomputable def Bfr250:FQ.R:=.le (.mul 4 (.add (.k 16) (.k 1))) (.add (.sub (.sub (.v 5) (.v 3)) (.v 6)) (.mul 2 (.v 4)))
private noncomputable def Bfr251:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 21))
private noncomputable def Bfr252:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr253:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr254:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr255:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr256:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr257:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr258:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 4) (.mul 2 (.v 2))) (.v 5)) (.mul 3 (.v 3)))
private noncomputable def Bfr259:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr260:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr261:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr262:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def Bfr263:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def Bfr264:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 12)
private noncomputable def Bfr265:FQ.R:=.le (.mul 7 (.v 17)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr266:FQ.R:=.le (.mul 8 (.v 17)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr267:FQ.R:=.eq (.v 18) (.mul 2 (.v 17))
private noncomputable def Bfr268:FQ.R:=.le (.mul 4 (.v 17)) (.v 18)
private noncomputable def Bfr269:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18533909 (.sub (.v 0) (.v 1))) (.mul 17519734 (.v 1))) (.mul (-16454536) (.v 2))) (.mul 5119912 (.v 3))) (.mul 8476445 (.sub (.v 4) (.v 5)))) (.mul (-13595756) (.v 6))) (.mul 5459152 (.v 9))) (.mul 247361 (.v 10))) (.mul 3472599 (.v 8))) (.mul 2623074 (.v 11))) (.mul 359132 (.v 12))) (.mul 11189 (.v 13))) (.mul 437176 (.v 14))) (.k 0)
private noncomputable def Bfr270:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def Bfr271:FQ.R:=.le (.k 64) (.v 15)
private noncomputable def Bfr272:FQ.R:=.le (.v 15) (.v 11)
private noncomputable def Bfr273:FQ.R:=.le (.mul (-6) (.v 15)) (.v 14)
private noncomputable def Bfr274:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18533909 (.sub (.v 0) (.v 1))) (.mul 17519734 (.v 1))) (.mul (-16454536) (.v 2))) (.mul 5119912 (.v 3))) (.mul 8476445 (.sub (.v 4) (.v 5)))) (.mul (-13595756) (.v 6))) (.mul 5459152 (.v 10))) (.mul 247361 (.v 11))) (.mul 3472599 (.v 9))) (.mul 2623074 (.v 12))) (.mul 359132 (.v 13))) (.mul 11189 (.v 14))) (.mul 437176 (.v 15))) (.k 0)
private noncomputable def Bfr275:FQ.R:=.le (.neg (.v 16)) (.v 13)
private noncomputable def Bfr276:FQ.R:=.le (.mul (-2) (.v 16)) (.v 14)
private noncomputable def Bfr277:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 11)
private noncomputable def Bfr278:FQ.R:=.le (.k 64) (.v 16)
private noncomputable def Bfr279:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 16)
private noncomputable def Bfr280:FQ.R:=.le (.mul (-4) (.v 16)) (.v 15)
private noncomputable def Bfr281:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 11)
private noncomputable def Bfr282:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def Bfr283:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 11) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def Bfr284:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def Bfr285:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 11))
private noncomputable def Bfr286:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.v 8) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 11))
private noncomputable def Bfr287:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 8))) (.k 3)))) (.mul 2 (.v 11))
private noncomputable def Bfr288:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 8)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 11))
private noncomputable def Bfr289:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def Bfr290:FQ.R:=.le (.v 11) (.k 219)
private noncomputable def Bfr291:FQ.R:=.le (.v 8) (.k 3)
private noncomputable def Bfr292:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 8))) (.k 2)) (.mul 3 (.add (.add (.v 11) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def Bfr293:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 8)
private noncomputable def Bfr294:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.v 8)
private noncomputable def Bfr295:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 6))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 6)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 7))
private noncomputable def Bfr296:FQ.R:=.le (.v 7) (.k 219)
private noncomputable def Bfr297:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def Bfr298:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def Bfr299:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 11)
private noncomputable def Bfr300:FQ.R:=.le (.v 16) (.mul 16 (.k 4))
private noncomputable def Bfr301:FQ.R:=.le (.mul 16 (.add (.k 4) (.k 1))) (.v 16)
private noncomputable def Bfr302:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def Bfr303:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 8)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 11))
private noncomputable def Bfr304:FQ.R:=.le (.neg (.v 15)) (.v 12)
private noncomputable def Bfr305:FQ.R:=.le (.mul (-2) (.v 15)) (.v 13)
private noncomputable def Bfr306:FQ.R:=.le (.mul 2 (.v 5)) (.v 8)
private noncomputable def Bfr307:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 10) (.mul 8 (.v 8))) (.mul 4 (.v 5))))
private noncomputable def Bfr308:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 15)
private noncomputable def Bfr309:FQ.R:=.le (.mul 2 (.v 15)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr310:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 15))
private noncomputable def Bfr311:FQ.R:=.le (.neg (.v 15)) (.v 13)
private noncomputable def Bfr312:FQ.R:=.le (.mul (-4) (.v 15)) (.v 14)
private noncomputable def Bfr313:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18533909 (.sub (.v 0) (.v 1))) (.mul 17519734 (.v 1))) (.mul (-16454536) (.v 2))) (.mul 5119912 (.v 3))) (.mul 8476445 (.sub (.v 4) (.v 5)))) (.mul (-13595756) (.v 6))) (.mul 5459152 (.v 11))) (.mul 247361 (.v 12))) (.mul 3472599 (.v 10))) (.mul 2623074 (.v 13))) (.mul 359132 (.v 14))) (.mul 11189 (.v 15))) (.mul 437176 (.v 16))) (.k 0)
private noncomputable def Bfr314:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 16))
private noncomputable def Bfr315:FQ.R:=.le (.neg (.v 16)) (.v 14)
private noncomputable def Bfr316:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr317:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def Bfr318:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 15))
private noncomputable def Bfr319:FQ.R:=.le (.add (.mul (-6) (.v 15)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def Bfr320:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18533909 (.sub (.v 0) (.v 1))) (.mul 17519734 (.v 1))) (.mul (-16454536) (.v 2))) (.mul 5119912 (.v 3))) (.mul 8476445 (.sub (.v 4) (.v 5)))) (.mul (-13595756) (.v 6))) (.mul 5459152 (.v 9))) (.mul 9861370 (.v 6))) (.mul 247361 (.v 10))) (.mul 3472599 (.v 8))) (.mul (-8027680) (.v 16))) (.mul 2623074 (.v 11))) (.mul 359132 (.v 12))) (.mul 11189 (.v 13))) (.mul 437176 (.v 14))) (.k 0)
private noncomputable def Bfr321:FQ.R:=.le (.v 15) (.v 16)
private noncomputable def Bfr322:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def Bfr323:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18533909 (.sub (.v 0) (.v 1))) (.mul 17519734 (.v 1))) (.mul (-16454536) (.v 2))) (.mul 5119912 (.v 3))) (.mul 8476445 (.sub (.v 4) (.v 5)))) (.mul (-13595756) (.v 6))) (.mul 5459152 (.v 10))) (.mul 9861370 (.v 6))) (.mul 247361 (.v 11))) (.mul 3472599 (.v 9))) (.mul (-8027680) (.v 17))) (.mul 2623074 (.v 12))) (.mul 359132 (.v 13))) (.mul 11189 (.v 14))) (.mul 437176 (.v 15))) (.k 0)
private noncomputable def Bfr324:FQ.R:=.le (.v 16) (.v 17)
private noncomputable def Bfr325:FQ.R:=.le (.add (.mul (-6) (.v 16)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def Bfr326:FQ.R:=.le (.add (.mul 2 (.v 17)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def Bfr327:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 16)
private noncomputable def Bfr328:FQ.R:=.le (.mul (-6) (.v 16)) (.v 15)
private noncomputable def Bfr329:FQ.R:=.le (.sub (.v 16) (.v 15)) (.v 9)
private noncomputable def Bfr330:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def Bfr331:FQ.R:=.le (.add (.v 15) (.v 6)) (.v 4)
private noncomputable def Bfr332:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 15))
private noncomputable def Bfr333:FQ.R:=.le (.sub (.v 17) (.v 16)) (.v 10)
private noncomputable def Bfr334:FQ.R:=.le (.v 17) (.v 4)
private noncomputable def Bfr335:FQ.R:=.le (.add (.v 16) (.v 6)) (.v 4)
private noncomputable def Bfr336:FQ.R:=.le (.mul 3 (.v 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr337:FQ.R:=.le (.sub (.v 18) (.v 16)) (.v 13)
private noncomputable def Bfr338:FQ.R:=.le (.sub (.v 18) (.mul 2 (.v 16))) (.v 14)
private noncomputable def Bfr339:FQ.R:=.le (.v 18) (.v 16)
private noncomputable def Bfr340:FQ.R:=.le (.mul (-2) (.v 16)) (.v 15)
private noncomputable def Bfr341:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def Bfr342:FQ.R:=.le (.sub (.v 17) (.v 15)) (.v 12)
private noncomputable def Bfr343:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 15))) (.v 13)
private noncomputable def Bfr344:FQ.R:=.le (.v 17) (.v 15)
private noncomputable def Bfr345:FQ.R:=.le (.mul (-2) (.v 15)) (.v 14)
private noncomputable def Bfr346:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def Bfr347:FQ.R:=.le (.v 18) (.mul 2 (.v 16))
private noncomputable def Bfr348:FQ.R:=.le (.mul 2 (.v 16)) (.v 13)
private noncomputable def Bfr349:FQ.R:=.le (.mul 0 (.v 16)) (.v 15)
private noncomputable def Bfr350:FQ.R:=.le (.v 17) (.mul 2 (.v 15))
private noncomputable def Bfr351:FQ.R:=.le (.mul 2 (.v 15)) (.v 12)
private noncomputable def Bfr352:FQ.R:=.le (.mul 0 (.v 15)) (.v 14)
private noncomputable def Bfr353:FQ.R:=.le (.v 18) (.mul 3 (.v 16))
private noncomputable def Bfr354:FQ.R:=.le (.mul 7 (.v 16)) (.v 15)
private noncomputable def Bfr355:FQ.R:=.le (.v 17) (.mul 3 (.v 15))
private noncomputable def Bfr356:FQ.R:=.le (.mul 7 (.v 15)) (.v 14)
private noncomputable def Bfr357:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr358:FQ.R:=.eq (.v 16) (.v 15)
private noncomputable def Bfr359:FQ.R:=.le (.mul 4 (.v 15)) (.v 12)
private noncomputable def Bfr360:FQ.R:=.le (.mul 3 (.v 15)) (.v 13)
private noncomputable def Bfr361:FQ.R:=.le (.mul 15 (.v 15)) (.v 14)
private noncomputable def Bfr362:FQ.R:=.le (.mul 2 (.v 16)) (.v 17)
private noncomputable def Bfr363:FQ.R:=.le (.add (.mul (-4) (.v 16)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def Bfr364:FQ.R:=.le (.mul 2 (.v 15)) (.v 16)
private noncomputable def Bfr365:FQ.R:=.le (.add (.mul (-4) (.v 15)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def Bfr366:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 16)) (.v 15))
private noncomputable def Bfr367:FQ.R:=.le (.mul 4 (.v 16)) (.v 12)
private noncomputable def Bfr368:FQ.R:=.le (.mul 4 (.v 16)) (.v 17)
private noncomputable def Bfr369:FQ.R:=.eq (.v 9) (.v 16)
private noncomputable def Bfr370:FQ.R:=.eq (.v 16) (.mul 3 (.v 15))
private noncomputable def Bfr371:FQ.R:=.le (.mul 4 (.v 15)) (.v 9)
private noncomputable def Bfr372:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr373:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 8)) (.v 4))
private noncomputable def Bfr374:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 16))
private noncomputable def Bfr375:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 16))
private noncomputable def Bfr376:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 16))
private noncomputable def Bfr377:FQ.R:=.le (.mul 3 (.v 16)) (.v 15)
private noncomputable def Bfr378:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 16))
private noncomputable def Bfr379:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 17)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def Bfr380:FQ.R:=.eq (.v 17) (.v 16)
private noncomputable def Bfr381:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 16))
private noncomputable def Bfr382:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def Bfr383:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 13))
private noncomputable def Bfr384:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 11))
private noncomputable def Bfr385:FQ.R:=.le (.mul 4 (.add (.k 13) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr386:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 8)) (.mul 3 (.v 6))) (.mul 2 (.k 0))
private noncomputable def Bfr387:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul 2 (.k 71))
private noncomputable def Bfr388:FQ.R:=.le (.v 5) (.v 6)
private noncomputable def Bfr389:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 22))
private noncomputable def Bfr390:FQ.R:=.le (.add (.sub (.sub (.v 3) (.mul 2 (.v 1))) (.v 4)) (.mul 3 (.v 2))) (.mul 2 (.k 0))
private noncomputable def Bfr391:FQ.R:=.le (.mul 2 (.add (.k 71) (.k 1))) (.sub (.add (.v 0) (.v 3)) (.v 2))
private noncomputable def Bfr392:FQ.R:=.le (.sub (.add (.v 2) (.v 5)) (.v 4)) (.mul 2 (.k 70))
private noncomputable def Bfr393:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def Bfr394:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 3))
private noncomputable def Bfr395:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 3)) (.mul 3 (.v 1)))
private noncomputable def Bfr396:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.add (.sub (.sub (.v 3) (.mul 2 (.v 1))) (.v 4)) (.mul 3 (.v 2)))
private noncomputable def Bfr397:FQ.R:=.le (.mul 2 (.add (.k 70) (.k 1))) (.sub (.add (.v 0) (.v 3)) (.v 2))
private noncomputable def Bfr398:FQ.R:=.le (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 11))
private noncomputable def Bfr399:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def Bfr400:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 14))
private noncomputable def Bfr401:FQ.R:=.le (.mul 4 (.add (.k 14) (.k 1))) (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def Bfr402:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 11))
private noncomputable def Bfr403:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr404:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def Bfr405:FQ.R:=.le (.mul 16 (.add (.k 4) (.k 1))) (.v 5)
private noncomputable def Bfr406:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 16))
private noncomputable def Bfr407:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 13))
private noncomputable def Bfr408:FQ.R:=.eq (.v 9) (.v 8)
private noncomputable def Bfr409:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 6)))) (.mul 2 (.v 7))
private noncomputable def Bfr410:FQ.R:=.le (.mul 16 (.add (.k 4) (.k 1))) (.v 8)
private noncomputable def Bfr411:FQ.R:=.le (.v 7) (.k 213)
private noncomputable def Bfr412:FQ.R:=.le (.mul 4 (.add (.k 13) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr413:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 17))
private noncomputable def Bfr414:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 11)
private noncomputable def Bfr415:FQ.R:=.le (.sub (.sub (.v 1) (.v 6)) (.v 2)) (.mul 2 (.neg (.k 15)))
private noncomputable def Bfr416:FQ.R:=.le (.add (.sub (.v 0) (.v 1)) (.v 3)) (.mul 4 (.k 33))
private noncomputable def Bfr417:FQ.R:=.le (.sub (.sub (.v 4) (.v 17)) (.v 6)) (.mul 2 (.neg (.k 15)))
private noncomputable def Bfr418:FQ.R:=.le (.sub (.add (.v 2) (.v 5)) (.v 4)) (.mul 2 (.k 97))
private noncomputable def Bfr419:FQ.R:=.le (.mul 4 (.add (.k 33) (.k 1))) (.add (.sub (.v 2) (.v 3)) (.v 5))
private noncomputable def Bfr420:FQ.R:=.le (.sub (.sub (.v 1) (.v 5)) (.v 2)) (.mul 2 (.neg (.k 15)))
private noncomputable def Bfr421:FQ.R:=.le (.mul 2 (.add (.k 97) (.k 1))) (.sub (.add (.v 0) (.v 3)) (.v 2))
private noncomputable def Bfr422:FQ.R:=.le (.mul 16 (.add (.k 5) (.k 1))) (.v 16)
private noncomputable def Bfr423:FQ.R:=.le (.mul 2 (.add (.neg (.k 15)) (.k 1))) (.sub (.sub (.v 4) (.v 17)) (.v 6))
private noncomputable def Bfr424:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 11))
private noncomputable def Bfr425:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 17)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr426:FQ.R:=.le (.mul 4 (.add (.k 16) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr427:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 11)
private noncomputable def Bfr428:FQ.R:=.le (.mul 7 (.v 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr429:FQ.R:=.le (.mul 8 (.v 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr430:FQ.R:=.eq (.v 17) (.mul 2 (.v 16))
private noncomputable def Bfr431:FQ.R:=.eq (.v 10) (.v 17)
private noncomputable def Bfr432:FQ.R:=.eq (.v 17) (.mul 3 (.v 16))
private noncomputable def Bfr433:FQ.R:=.le (.mul 4 (.v 16)) (.v 10)
private noncomputable def Bfr434:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18568269 (.sub (.v 0) (.v 1))) (.mul 17508275 (.v 1))) (.mul (-16443695) (.v 2))) (.mul 5063789 (.v 3))) (.mul 8523645 (.sub (.v 4) (.v 5)))) (.mul (-7329507) (.v 6))) (.mul 5088514 (.v 9))) (.mul 247198 (.v 10))) (.mul 3526531 (.v 8))) (.mul 2462300 (.v 11))) (.mul 406732 (.v 12))) (.mul 82571 (.v 13))) (.mul 410380 (.v 14))) (.k 0)
private noncomputable def Bfr435:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18568269 (.sub (.v 0) (.v 1))) (.mul 17508275 (.v 1))) (.mul (-16443695) (.v 2))) (.mul 5063789 (.v 3))) (.mul 8523645 (.sub (.v 4) (.v 5)))) (.mul (-7329507) (.v 6))) (.mul 5088514 (.v 10))) (.mul 247198 (.v 11))) (.mul 3526531 (.v 9))) (.mul 2462300 (.v 12))) (.mul 406732 (.v 13))) (.mul 82571 (.v 14))) (.mul 410380 (.v 15))) (.k 0)
private noncomputable def Bfr436:FQ.R:=.le (.v 6) (.add (.add (.mul 2 (.v 3)) (.v 0)) (.k 1))
private noncomputable def Bfr437:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def Bfr438:FQ.R:=.le (.v 6) (.k 3)
private noncomputable def Bfr439:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def Bfr440:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def Bfr441:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 10)
private noncomputable def Bfr442:FQ.R:=.le (.v 15) (.mul 16 (.k 4))
private noncomputable def Bfr443:FQ.R:=.le (.v 3) (.k 17)
private noncomputable def Bfr444:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def Bfr445:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def Bfr446:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18568269 (.sub (.v 0) (.v 1))) (.mul 17508275 (.v 1))) (.mul (-16443695) (.v 2))) (.mul 5063789 (.v 3))) (.mul 8523645 (.sub (.v 4) (.v 5)))) (.mul (-7329507) (.v 6))) (.mul 5088514 (.v 9))) (.mul 3612093 (.v 6))) (.mul 247198 (.v 10))) (.mul 3526531 (.v 8))) (.mul (-8030294) (.v 16))) (.mul 2462300 (.v 11))) (.mul 406732 (.v 12))) (.mul 82571 (.v 13))) (.mul 410380 (.v 14))) (.k 0)
private noncomputable def Bfr447:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18568269 (.sub (.v 0) (.v 1))) (.mul 17508275 (.v 1))) (.mul (-16443695) (.v 2))) (.mul 5063789 (.v 3))) (.mul 8523645 (.sub (.v 4) (.v 5)))) (.mul (-7329507) (.v 6))) (.mul 5088514 (.v 10))) (.mul 3612093 (.v 6))) (.mul 247198 (.v 11))) (.mul 3526531 (.v 9))) (.mul (-8030294) (.v 17))) (.mul 2462300 (.v 12))) (.mul 406732 (.v 13))) (.mul 82571 (.v 14))) (.mul 410380 (.v 15))) (.k 0)
private noncomputable def Bfr448:FQ.R:=.le (.v 16) (.v 14)
private noncomputable def Bfr449:FQ.R:=.le (.sub (.sub (.v 3) (.v 9)) (.v 4)) (.mul 2 (.neg (.k 14)))
private noncomputable def Bfr450:FQ.R:=.le (.sub (.sub (.v 4) (.v 17)) (.v 6)) (.mul 2 (.neg (.k 14)))
private noncomputable def Bfr451:FQ.R:=.le (.mul 2 (.add (.neg (.k 14)) (.k 1))) (.sub (.sub (.v 4) (.v 17)) (.v 6))
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr79,Bfr59],[1,1]⟩,⟨[Bfr59,Bfr79],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr59,Bfr60,Bfr61],[2,1,1]⟩,⟨[Bfr126,Bfr79,Bfr127],[1,1,1]⟩,⟨[Bfr132,Bfr133,Bfr134],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr393,Bfr394,Bfr395,Bfr193],[2,1,1,4]⟩]
private theorem Bfrk2:FQ.allOk 4 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr55,Bfr56,Bfr57,Bfr58],[1,1,1,1]⟩]
private theorem Bfrk3:FQ.allOk 5 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr204,Bfr205,Bfr206,Bfr207,Bfr208],[4,1,4,4,10]⟩,⟨[Bfr244,Bfr204,Bfr245,Bfr246,Bfr247],[1,2,2,1,2]⟩,⟨[Bfr253,Bfr2,Bfr256,Bfr259,Bfr260,Bfr261],[2,1,1,1,(-3),1]⟩,⟨[Bfr244,Bfr204,Bfr403,Bfr404,Bfr208],[1,2,2,1,2]⟩,⟨[Bfr204,Bfr205,Bfr420,Bfr421,Bfr247],[4,1,4,4,10]⟩]
private theorem Bfrk4:FQ.allOk 6 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr197,Bfr23,Bfr198,Bfr199,Bfr200,Bfr201,Bfr202,Bfr203],[40,20,3,6,(-1),10,13,4]⟩,⟨[Bfr253,Bfr9,Bfr254,Bfr255,Bfr256,Bfr257,Bfr258],[80,24,7,14,3,12,17]⟩,⟨[Bfr3,Bfr23,Bfr382,Bfr198,Bfr199,Bfr200,Bfr201,Bfr383],[16,16,10,4,8,(-3),8,12]⟩,⟨[Bfr388,Bfr198,Bfr200,Bfr389,Bfr390,Bfr391],[6,(-3),1,13,3,4]⟩,⟨[Bfr388,Bfr198,Bfr200,Bfr396,Bfr397,Bfr398],[6,(-3),1,10,4,13]⟩,⟨[Bfr197,Bfr23,Bfr198,Bfr199,Bfr200,Bfr201,Bfr399,Bfr400],[8,12,3,6,(-1),6,5,4]⟩,⟨[Bfr197,Bfr388,Bfr198,Bfr200,Bfr389,Bfr399,Bfr401],[16,6,(-3),1,6,1,4]⟩,⟨[Bfr3,Bfr23,Bfr198,Bfr199,Bfr200,Bfr201,Bfr405,Bfr406],[16,16,4,8,(-3),8,10,12]⟩,⟨[Bfr23,Bfr198,Bfr199,Bfr200,Bfr201,Bfr415,Bfr416,Bfr66],[12,(-6),6,(-1),6,18,4,24]⟩]
private theorem Bfrk5:FQ.allOk 7 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr3,Bfr90,Bfr22,Bfr55,Bfr141,Bfr142,Bfr143,Bfr144,Bfr145,Bfr146],[14,6,1,2,2,2,2,5,(-1),1]⟩,⟨[Bfr3,Bfr90,Bfr22,Bfr55,Bfr141,Bfr142,Bfr143,Bfr144,Bfr145,Bfr147],[14,6,1,2,2,1,2,5,(-1),1]⟩,⟨[Bfr180,Bfr55,Bfr181,Bfr22,Bfr182,Bfr183,Bfr184,Bfr185,Bfr186,Bfr187],[5,3,3,11,1,6,(-1),4,10,4]⟩,⟨[Bfr180,Bfr142,Bfr182,Bfr218,Bfr183,Bfr184,Bfr219,Bfr193,Bfr220],[14,10,4,12,8,(-3),6,6,12]⟩,⟨[Bfr2,Bfr22,Bfr182,Bfr218,Bfr183,Bfr184,Bfr219,Bfr193,Bfr232,Bfr233],[20,36,12,36,24,(-9),28,28,30,36]⟩,⟨[Bfr22,Bfr182,Bfr218,Bfr183,Bfr184,Bfr219,Bfr193,Bfr249,Bfr250,Bfr251],[96,32,121,114,(-19),48,48,50,95,76]⟩,⟨[Bfr23,Bfr181,Bfr155,Bfr294,Bfr295,Bfr9,Bfr296,Bfr260,Bfr297,Bfr298],[5,42,10,(-10),1,60,2,(-42),80,80]⟩,⟨[Bfr180,Bfr55,Bfr181,Bfr22,Bfr143,Bfr182,Bfr184,Bfr392,Bfr232],[10,6,6,6,8,2,(-3),12,26]⟩,⟨[Bfr180,Bfr55,Bfr181,Bfr22,Bfr143,Bfr182,Bfr184,Bfr418,Bfr419],[15,9,9,9,12,3,2,18,26]⟩,⟨[Bfr55,Bfr436,Bfr155,Bfr437,Bfr294,Bfr295,Bfr9,Bfr296,Bfr438,Bfr439],[82,40,10,82,(-10),1,60,2,40,87]⟩]
private theorem Bfrk6:FQ.allOk 9 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr9,Bfr3,Bfr153,Bfr55,Bfr154,Bfr155,Bfr156,Bfr157,Bfr158,Bfr159,Bfr160],[16,56,24,8,8,13,8,24,(-4),(-1),20]⟩,⟨[Bfr164,Bfr3,Bfr90,Bfr55,Bfr154,Bfr155,Bfr156,Bfr158,Bfr159,Bfr165,Bfr166],[10,14,6,2,2,7,12,(-6),1,10,6]⟩,⟨[Bfr164,Bfr3,Bfr90,Bfr153,Bfr55,Bfr154,Bfr156,Bfr158,Bfr159,Bfr173,Bfr174],[4,14,6,6,2,2,5,(-6),1,1,3]⟩,⟨[Bfr180,Bfr155,Bfr156,Bfr221,Bfr222,Bfr223,Bfr224,Bfr193,Bfr225,Bfr226,Bfr227],[332,142,88,(-44),(-9),4,4,84,288,164,8]⟩,⟨[Bfr180,Bfr55,Bfr181,Bfr221,Bfr408,Bfr222,Bfr185,Bfr409,Bfr410,Bfr233,Bfr411],[80,336,336,220,440,(-85),120,8,70,20,16]⟩,⟨[Bfr180,Bfr55,Bfr181,Bfr221,Bfr408,Bfr222,Bfr185,Bfr409,Bfr410,Bfr449,Bfr411],[20,42,42,25,55,(-10),15,1,5,5,2]⟩]
private theorem Bfrk7:FQ.allOk 10 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr269,Bfr270,Bfr2,Bfr5,Bfr1,Bfr8,Bfr24,Bfr9,Bfr118,Bfr11,Bfr12,Bfr84,Bfr13,Bfr7,Bfr6,Bfr14],[1,5459152,7030733,1014175,2623074,247361,3472599,3107356,5369089,3107356,5119311,601,(-5119311),359132,11189,437176]⟩,⟨[Bfr434,Bfr270,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr24,Bfr9,Bfr357,Bfr118,Bfr11,Bfr13,Bfr7,Bfr6,Bfr14],[6,30531084,48833361,3767614,10127578,14773800,1483188,21159186,56495913,17292406,14901113,29075929,(-10127578),2440392,495426,2462280]⟩]
private theorem Bfrk8:FQ.allOk 15 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr269,Bfr270,Bfr2,Bfr5,Bfr8,Bfr24,Bfr9,Bfr118,Bfr271,Bfr11,Bfr12,Bfr84,Bfr13,Bfr7,Bfr6,Bfr272,Bfr273],[1,5459152,7030733,1014175,247361,3472599,3107356,5369089,18,3107356,5119311,601,(-5119311),359132,11189,2623074,437176]⟩,⟨[Bfr269,Bfr270,Bfr304,Bfr305,Bfr22,Bfr3,Bfr23,Bfr5,Bfr306,Bfr307,Bfr271,Bfr33,Bfr11,Bfr12,Bfr308,Bfr272,Bfr273],[6,32754912,2154792,67134,30229955,92915468,1739949,6085050,8962266,494722,10338136,31966298,19435401,60402792,(-12627088),15738444,2623056]⟩,⟨[Bfr269,Bfr270,Bfr304,Bfr305,Bfr22,Bfr3,Bfr5,Bfr1,Bfr24,Bfr306,Bfr307,Bfr271,Bfr33,Bfr11,Bfr12,Bfr309,Bfr273],[6,32754912,2154792,67134,31969904,96395366,6085050,15738444,1739949,7222317,494722,7226780,31966298,21175350,60402792,12627088,2623056]⟩,⟨[Bfr269,Bfr270,Bfr304,Bfr37,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr271,Bfr310,Bfr311,Bfr312,Bfr65,Bfr66,Bfr67,Bfr241],[12,65509824,4309584,40952084,160967964,8309548,20479648,31476888,2968332,1035,25429335,134268,5246112,122196988,115535840,101717340,41671188]⟩,⟨[Bfr269,Bfr270,Bfr304,Bfr2,Bfr73,Bfr5,Bfr1,Bfr8,Bfr24,Bfr271,Bfr62,Bfr310,Bfr311,Bfr312,Bfr66,Bfr67,Bfr45],[4,21836608,1436528,15693508,20479648,4056700,10492296,989444,13890396,345,33905780,8476445,44756,1748704,65818144,33905780,54383024]⟩,⟨[Bfr269,Bfr270,Bfr304,Bfr2,Bfr5,Bfr1,Bfr8,Bfr24,Bfr271,Bfr62,Bfr310,Bfr311,Bfr312,Bfr65,Bfr66,Bfr67,Bfr69],[4,21836608,1436528,70076532,4056700,10492296,989444,13890396,345,2404,8476445,44756,1748704,54383024,65818144,33905780,20479648]⟩,⟨[Bfr269,Bfr270,Bfr304,Bfr37,Bfr3,Bfr55,Bfr70,Bfr1,Bfr8,Bfr24,Bfr271,Bfr33,Bfr310,Bfr311,Bfr312,Bfr67,Bfr72],[4,21836608,1436528,46940518,50395218,23136014,27192714,10492296,989444,13890396,345,7442506,8476445,44756,1748704,33905780,61098494]⟩,⟨[Bfr269,Bfr270,Bfr304,Bfr2,Bfr5,Bfr1,Bfr8,Bfr24,Bfr271,Bfr310,Bfr311,Bfr312,Bfr85,Bfr316,Bfr67,Bfr86,Bfr153],[4,21836608,1436528,70078936,4056700,10492296,989444,13890396,345,8476445,44756,1748704,65818144,27192714,33905780,54383024,61098494]⟩,⟨[Bfr269,Bfr270,Bfr304,Bfr2,Bfr5,Bfr1,Bfr8,Bfr24,Bfr271,Bfr310,Bfr311,Bfr312,Bfr85,Bfr67,Bfr86,Bfr302,Bfr317],[4,21836608,1436528,70078936,4056700,10492296,989444,13890396,345,8476445,44756,1748704,11432716,33905780,54383024,20479648,54385428]⟩,⟨[Bfr269,Bfr270,Bfr304,Bfr305,Bfr37,Bfr2,Bfr5,Bfr8,Bfr306,Bfr80,Bfr271,Bfr33,Bfr84,Bfr62,Bfr310,Bfr272,Bfr273],[4,21836608,1436528,44756,17274200,52802332,4056700,989444,13890396,6124988,6950477,37108824,14354660,33905780,8476445,10492296,1748704]⟩,⟨[Bfr269,Bfr270,Bfr304,Bfr305,Bfr37,Bfr2,Bfr5,Bfr1,Bfr8,Bfr306,Bfr80,Bfr271,Bfr33,Bfr84,Bfr62,Bfr318,Bfr319],[4,21836608,1436528,44756,17274200,52802332,4056700,10492296,989444,13890396,6124988,4934626,37108824,14354660,33905780,8476445,1748704]⟩,⟨[Bfr434,Bfr270,Bfr2,Bfr55,Bfr70,Bfr8,Bfr24,Bfr9,Bfr357,Bfr118,Bfr271,Bfr11,Bfr13,Bfr7,Bfr6,Bfr272,Bfr273],[6,30531084,48833361,3767614,10127578,1483188,21159186,56495913,17292406,14901113,120,29075929,(-10127578),2440392,495426,14773800,2462280]⟩,⟨[Bfr434,Bfr270,Bfr304,Bfr305,Bfr2,Bfr5,Bfr1,Bfr46,Bfr306,Bfr12,Bfr308,Bfr312,Bfr440,Bfr66,Bfr441,Bfr442,Bfr47],[4,20354056,1626928,330284,49777944,4239976,9849200,34094580,17047290,20255156,(-5063789),1641520,2941166,25264468,988792,3789787,25031708]⟩,⟨[Bfr434,Bfr270,Bfr304,Bfr305,Bfr22,Bfr3,Bfr90,Bfr23,Bfr5,Bfr306,Bfr307,Bfr271,Bfr11,Bfr12,Bfr308,Bfr272,Bfr273],[12,61062168,4880784,990852,70626162,183092600,63256448,4468962,12719928,18587364,988792,18217039,38487258,120092988,(-25079287),29547600,4924560]⟩,⟨[Bfr434,Bfr270,Bfr304,Bfr305,Bfr90,Bfr5,Bfr1,Bfr24,Bfr306,Bfr307,Bfr271,Bfr33,Bfr11,Bfr12,Bfr35,Bfr309,Bfr273],[12,61062168,4880784,990852,42336310,12719928,29547600,4468962,14118402,988792,13748726,20920138,42956220,24077726,96015262,25079287,4924560]⟩,⟨[Bfr434,Bfr270,Bfr304,Bfr2,Bfr5,Bfr1,Bfr8,Bfr24,Bfr306,Bfr80,Bfr271,Bfr62,Bfr310,Bfr311,Bfr312,Bfr66,Bfr65],[4,20354056,1626928,45001392,4239976,9849200,988792,7186412,6919712,20255156,353,4776552,8523645,330284,1641520,65774780,29318028]⟩,⟨[Bfr434,Bfr270,Bfr304,Bfr2,Bfr5,Bfr1,Bfr8,Bfr24,Bfr271,Bfr310,Bfr311,Bfr312,Bfr85,Bfr316,Bfr67,Bfr86,Bfr153],[4,20354056,1626928,70033100,4239976,9849200,988792,14106124,353,8523645,330284,1641520,65774780,27174868,34094580,29318028,61269448]⟩,⟨[Bfr434,Bfr270,Bfr304,Bfr2,Bfr5,Bfr1,Bfr8,Bfr24,Bfr271,Bfr310,Bfr311,Bfr312,Bfr85,Bfr67,Bfr86,Bfr302,Bfr317],[4,20354056,1626928,70033100,4239976,9849200,988792,14106124,353,8523645,330284,1641520,11425044,34094580,29318028,20255156,54349736]⟩,⟨[Bfr434,Bfr270,Bfr304,Bfr305,Bfr2,Bfr5,Bfr8,Bfr306,Bfr30,Bfr80,Bfr271,Bfr33,Bfr84,Bfr62,Bfr310,Bfr272,Bfr273],[4,20354056,1626928,330284,45001392,4239976,988792,14106124,2570368,3311964,6236229,29318028,16943192,34094580,8523645,9849200,1641520]⟩,⟨[Bfr434,Bfr270,Bfr304,Bfr305,Bfr2,Bfr5,Bfr1,Bfr8,Bfr306,Bfr30,Bfr80,Bfr271,Bfr33,Bfr84,Bfr62,Bfr318,Bfr319],[4,20354056,1626928,330284,45001392,4239976,9849200,988792,14106124,2570368,3311964,4910674,29318028,16943192,34094580,8523645,1641520]⟩]
private theorem Bfrk9:FQ.allOk 16 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14,Bfr15,Bfr16],[5,66868000,296748640,494477760,599,7445610,74790020,3263225,32747450,161434823,7500000,176434224,445804406,(-342028779),17442750,26906825,6425695]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr276,Bfr3,Bfr5,Bfr7,Bfr277,Bfr46,Bfr93,Bfr278,Bfr33,Bfr11,Bfr12,Bfr35,Bfr279,Bfr280,Bfr281],[6,32754912,2154792,67134,17346781,6085050,15738444,326633,15931255,6114298,7127180,9098267,10470223,39960493,64130555,(-19908464),2623056,1157533]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr29,Bfr270,Bfr282,Bfr283,Bfr278,Bfr33,Bfr11,Bfr279,Bfr280,Bfr34],[6,32754912,2154792,67134,4022670,24410218,6085050,15738444,60402792,1739949,7222317,494722,14946502,56376516,21175350,(-27727786),2623056,60402792]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr276,Bfr2,Bfr3,Bfr23,Bfr5,Bfr7,Bfr29,Bfr46,Bfr282,Bfr278,Bfr12,Bfr279,Bfr280,Bfr284,Bfr285],[2,10918304,718264,22378,6989652,12306676,6185227,2028350,5246148,2473610,873223,8476445,773138,25081484,(-5033566),874352,1531247,247361]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr276,Bfr37,Bfr2,Bfr3,Bfr5,Bfr7,Bfr29,Bfr270,Bfr9,Bfr278,Bfr11,Bfr12,Bfr279,Bfr280,Bfr286],[2,10918304,718264,22378,3709213,11936872,11581916,2028350,5246148,7420830,6945198,16952890,773138,16952890,5292604,(-5033566),874352,247361]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr276,Bfr3,Bfr24,Bfr5,Bfr7,Bfr270,Bfr46,Bfr282,Bfr118,Bfr278,Bfr12,Bfr279,Bfr280,Bfr39,Bfr287],[2,10918304,718264,22378,2417044,2404,2028350,5246148,1962377,1304401,4982821,6987248,773138,17663058,(-5033566),874352,3709213,247361]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr276,Bfr3,Bfr90,Bfr5,Bfr7,Bfr1,Bfr282,Bfr278,Bfr12,Bfr35,Bfr279,Bfr280,Bfr284,Bfr288,Bfr289],[36,196529472,12928752,402804,5453217372,5354885366,36510300,94430664,5514418,152576010,257590634,345347651,1364729281,(-334278338),15738336,27562446,1695289,135623120]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr276,Bfr5,Bfr7,Bfr29,Bfr282,Bfr278,Bfr33,Bfr279,Bfr280,Bfr284,Bfr288,Bfr153,Bfr290,Bfr66,Bfr291],[58,316630816,20829656,648962,58822150,152138292,1042755993,245816905,112801722,707496143,(-236354134),25356208,44406163,16211541,675737564,18076144,246866945,254167287]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr29,Bfr282,Bfr278,Bfr279,Bfr280,Bfr284,Bfr288,Bfr292,Bfr66,Bfr293],[150,818872800,53869800,1678350,1952355320,155990715,152126250,393461100,1623754695,635733375,46480760,(-366012860),65576400,114843525,15100698,2300918,2468180400,450212625]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr276,Bfr2,Bfr3,Bfr5,Bfr7,Bfr29,Bfr282,Bfr12,Bfr279,Bfr280,Bfr284,Bfr288,Bfr153,Bfr299,Bfr300],[150,818872800,53869800,1678350,588456066,1610534380,152126250,393461100,96160,635733375,2039357390,(-192008720),65576400,114843525,1202,1271442710,37101746,127523380]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr29,Bfr282,Bfr33,Bfr12,Bfr279,Bfr280,Bfr284,Bfr288,Bfr153,Bfr301],[2,10918304,718264,22378,449469,15558996,2028350,5246148,19788880,8476445,18101404,7403834,(-5033566),874352,1531247,247361,12005670,773138]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr276,Bfr2,Bfr5,Bfr7,Bfr29,Bfr270,Bfr9,Bfr118,Bfr278,Bfr11,Bfr279,Bfr280,Bfr288,Bfr292,Bfr302],[295,1610449840,105943940,3300755,1217249595,299181625,773806830,414491945,1024416705,3801189250,1447652405,21283490,2427044060,(-649696620),128966920,8659438,18550873,2103860140]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr29,Bfr270,Bfr9,Bfr278,Bfr33,Bfr11,Bfr12,Bfr279,Bfr280,Bfr303],[2,10918304,718264,22378,5396689,15196616,2028350,5246148,17315270,6945198,7058450,773138,8206964,12005670,345384,(-5033566),874352,247361]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr37,Bfr2,Bfr55,Bfr70,Bfr7,Bfr1,Bfr270,Bfr278,Bfr314,Bfr315,Bfr280,Bfr66,Bfr67,Bfr78,Bfr39],[6,32754912,2154792,81574536,80483982,4154774,10239824,15738444,1484166,20835594,15275141,27989291,67134,2623056,57767920,50858670,122196988,61098494]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr37,Bfr2,Bfr55,Bfr70,Bfr7,Bfr270,Bfr278,Bfr314,Bfr315,Bfr280,Bfr66,Bfr67,Bfr78,Bfr39,Bfr286],[12,65509824,4309584,155728242,83791332,13256768,25426868,31476888,41671188,31787087,57215387,134268,5246112,95746960,101717340,298813396,127144208,1484166]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr37,Bfr2,Bfr55,Bfr70,Bfr7,Bfr270,Bfr278,Bfr314,Bfr315,Bfr280,Bfr66,Bfr67,Bfr78,Bfr39,Bfr288],[2,10918304,718264,25954707,11491612,3033998,5062348,5246148,6945198,6740787,10978837,22378,874352,12659680,16952890,53924916,17068018,247361]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr37,Bfr2,Bfr55,Bfr70,Bfr7,Bfr270,Bfr278,Bfr314,Bfr315,Bfr280,Bfr66,Bfr67,Bfr78,Bfr39,Bfr303],[12,65509824,4309584,155728242,54108012,23151208,35321308,31476888,41671188,41681527,67109827,134268,5246112,56169200,101717340,318602276,107355328,1484166]⟩,⟨[Bfr274,Bfr8,Bfr275,Bfr37,Bfr2,Bfr5,Bfr7,Bfr1,Bfr80,Bfr278,Bfr314,Bfr315,Bfr280,Bfr65,Bfr66,Bfr81,Bfr82,Bfr281],[12,65509824,4309584,96157722,9893904,12170100,31476888,653266,200342904,1035,25429335,134268,5246112,55416020,197454432,121776224,11575330,2315066]⟩,⟨[Bfr320,Bfr270,Bfr304,Bfr305,Bfr37,Bfr2,Bfr90,Bfr5,Bfr1,Bfr8,Bfr24,Bfr306,Bfr80,Bfr271,Bfr321,Bfr319,Bfr322],[2,10918304,718264,22378,7468772,40755826,32909072,2028350,5246148,494722,3588665,3356533,10239824,11841288,17850420,874352,16952890]⟩,⟨[Bfr320,Bfr270,Bfr304,Bfr305,Bfr37,Bfr2,Bfr90,Bfr55,Bfr70,Bfr1,Bfr8,Bfr306,Bfr30,Bfr271,Bfr321,Bfr96,Bfr273,Bfr322],[3,16377456,1077396,33567,11203158,33982963,24290219,2077387,5119912,7869222,742083,10417797,4593741,28001756,37015454,1279978,1311528,30549247]⟩,⟨[Bfr320,Bfr305,Bfr2,Bfr90,Bfr55,Bfr70,Bfr1,Bfr8,Bfr306,Bfr30,Bfr329,Bfr271,Bfr171,Bfr330,Bfr331,Bfr332,Bfr7,Bfr273],[3,33567,64532210,12649714,2077387,5119912,7869222,742083,10417797,4593741,16377456,1089861,11640505,7705584,22843663,(-1279978),1077396,1311528]⟩,⟨[Bfr320,Bfr270,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr24,Bfr46,Bfr306,Bfr357,Bfr271,Bfr105,Bfr135,Bfr358,Bfr359,Bfr360,Bfr361],[6,32754912,70675764,4154774,10239824,15738444,1484166,5214477,22406316,15621117,9808218,330,(-10239824),28883960,48166080,2154792,67134,2623056]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr22,Bfr3,Bfr90,Bfr23,Bfr5,Bfr7,Bfr277,Bfr93,Bfr278,Bfr11,Bfr12,Bfr279,Bfr280,Bfr281],[36,183186504,14642352,2972556,463375276,879953722,54563062,95912480,38159784,88642800,1846066,37111376,40114669,62493236,627632916,(-119796853),14773680,7053062]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr22,Bfr5,Bfr7,Bfr29,Bfr270,Bfr9,Bfr30,Bfr283,Bfr278,Bfr33,Bfr11,Bfr279,Bfr280,Bfr34],[6,30531084,2440392,495426,9129292,6359964,14773800,60046494,9293682,9959324,24077726,494396,14270903,31628224,21478110,(-27551267),2462280,60046494]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr22,Bfr2,Bfr5,Bfr7,Bfr29,Bfr270,Bfr282,Bfr278,Bfr11,Bfr12,Bfr35,Bfr279,Bfr280,Bfr285],[4,20354056,1626928,330284,10985302,14181432,4239976,9849200,4943960,11377574,2728550,1154173,14318740,23512610,26406306,(-10007749),1641520,494396]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr22,Bfr2,Bfr23,Bfr5,Bfr7,Bfr29,Bfr270,Bfr9,Bfr278,Bfr11,Bfr12,Bfr279,Bfr280,Bfr286],[4,20354056,1626928,330284,6041342,24069352,11574426,4239976,9849200,14831880,14106124,10945728,1154173,22520154,10367236,(-10007749),1641520,494396]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr22,Bfr3,Bfr24,Bfr5,Bfr7,Bfr282,Bfr278,Bfr12,Bfr71,Bfr279,Bfr280,Bfr284,Bfr39,Bfr287],[4,20354056,1626928,330284,17940992,23799300,11940718,4239976,9849200,17047290,1154173,44787040,2240714,(-10007749),1641520,2941166,325224,494396]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr22,Bfr3,Bfr90,Bfr5,Bfr7,Bfr1,Bfr282,Bfr278,Bfr12,Bfr279,Bfr280,Bfr284,Bfr288,Bfr289],[12,61062168,4880784,990852,532530739,2742237710,1795193714,12719928,29547600,1829890,51141870,85231949,572184168,(-111792677),4924560,8823498,568243,45459440]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr23,Bfr5,Bfr7,Bfr29,Bfr282,Bfr278,Bfr279,Bfr280,Bfr284,Bfr288,Bfr66,Bfr153,Bfr290,Bfr45],[244,1241597416,99242608,20147324,514009896,258638536,600801200,2801324000,1039884690,118988493,(-659056629),100132720,179411126,35016550,4012261580,865428484,9716788,1613316958]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr29,Bfr282,Bfr278,Bfr279,Bfr280,Bfr284,Bfr288,Bfr66,Bfr292,Bfr293],[300,1526554200,122019600,24771300,2025214355,314961060,317998200,738690000,3239044980,1278546750,63041465,(-727059665),123114000,220587450,30023247,4933108500,4704302,907749750]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr2,Bfr23,Bfr5,Bfr7,Bfr29,Bfr282,Bfr278,Bfr279,Bfr280,Bfr284,Bfr288,Bfr66,Bfr153,Bfr45],[4,20354056,1626928,330284,9716788,14798056,4239976,9849200,39551680,17047290,1154173,(-10007749),1641520,2941166,494396,65774780,9408604,26846048]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr37,Bfr5,Bfr7,Bfr29,Bfr270,Bfr282,Bfr118,Bfr33,Bfr279,Bfr280,Bfr288,Bfr66,Bfr153,Bfr301],[4,20354056,1626928,330284,6966724,4239976,9849200,39551680,4457862,9648262,14798056,5081268,(-10007749),1641520,494396,60693512,9408604,1154173]⟩]
private theorem Bfrk10:FQ.allOk 17 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr2,Bfr23,Bfr5,Bfr7,Bfr29,Bfr282,Bfr278,Bfr279,Bfr280,Bfr284,Bfr288,Bfr66,Bfr45,Bfr443],[2,10177028,813464,165142,4858394,12103330,2119988,4924600,19775840,8523645,1753162,(-6179950),820760,1470583,247198,32887390,13423024,4704302]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr2,Bfr23,Bfr5,Bfr7,Bfr282,Bfr279,Bfr280,Bfr284,Bfr288,Bfr66,Bfr292,Bfr45,Bfr444,Bfr300],[54,274779756,21963528,4458834,546469278,326789910,57239676,132964200,230138415,1235990,22160520,39705741,741594,887959530,3955168,372309568,466259046,120759266]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr2,Bfr23,Bfr5,Bfr7,Bfr29,Bfr282,Bfr279,Bfr280,Bfr284,Bfr288,Bfr66,Bfr292,Bfr45,Bfr301],[300,1526554200,122019600,24771300,1222710810,1815499500,317998200,738690000,2331295230,1278546750,(-727059665),123114000,220587450,30023247,4933108500,4704302,2025214355,63041465]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr2,Bfr5,Bfr7,Bfr29,Bfr46,Bfr282,Bfr279,Bfr280,Bfr284,Bfr288,Bfr66,Bfr292,Bfr302,Bfr47],[40,203540560,16269280,3302840,339544210,42399760,98492000,83890090,494232460,170472900,(-88535760),16415200,29411660,1481441,657747800,2308346,252165860,220001115]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr2,Bfr5,Bfr7,Bfr270,Bfr283,Bfr278,Bfr279,Bfr280,Bfr288,Bfr85,Bfr196,Bfr67,Bfr86,Bfr445],[300,1526554200,122019600,24771300,3262339316,317998200,738690000,945056052,4704302,63041465,(-727059665),123114000,30023247,4933108500,2401859760,2613545124,2048735865,6478089960]⟩,⟨[Bfr435,Bfr8,Bfr275,Bfr276,Bfr2,Bfr5,Bfr7,Bfr29,Bfr270,Bfr9,Bfr30,Bfr278,Bfr33,Bfr11,Bfr12,Bfr279,Bfr280,Bfr303],[4,20354056,1626928,330284,16341504,4239976,9849200,34607720,14106124,28561496,14242756,1154173,2160072,24206660,479316,(-10007749),1641520,494396]⟩,⟨[Bfr446,Bfr270,Bfr304,Bfr305,Bfr37,Bfr2,Bfr90,Bfr5,Bfr1,Bfr8,Bfr24,Bfr306,Bfr80,Bfr271,Bfr321,Bfr319,Bfr322],[1,5088514,406732,82571,3717414,20364536,16443695,1059994,2462300,247198,1796603,1729928,5063789,5982842,9016996,410380,8523645]⟩,⟨[Bfr446,Bfr270,Bfr304,Bfr305,Bfr37,Bfr2,Bfr90,Bfr55,Bfr70,Bfr1,Bfr8,Bfr306,Bfr30,Bfr271,Bfr321,Bfr96,Bfr273,Bfr322],[12,61062168,4880784,990852,44608968,138171584,98656720,7535228,20255156,29547600,2966376,42318372,17646996,112304416,148714264,5063789,4924560,122538896]⟩,⟨[Bfr446,Bfr305,Bfr2,Bfr90,Bfr55,Bfr70,Bfr1,Bfr8,Bfr306,Bfr30,Bfr329,Bfr271,Bfr171,Bfr330,Bfr331,Bfr332,Bfr7,Bfr273],[12,990852,260710480,56028152,7535228,20255156,29547600,2966376,42318372,17646996,61062168,4773882,42628568,35301360,87237536,(-5063789),4880784,4924560]⟩,⟨[Bfr446,Bfr270,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr24,Bfr46,Bfr306,Bfr357,Bfr271,Bfr105,Bfr135,Bfr358,Bfr359,Bfr360,Bfr361],[6,30531084,71137845,3767614,10127578,14773800,1483188,5477286,22304484,15681900,9889035,282,(-10127578),29075929,48181764,2440392,495426,2462280]⟩]
private theorem Bfrk11:FQ.allOk 17 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr7,Bfr8,Bfr9,Bfr10,Bfr17,Bfr11,Bfr12,Bfr13,Bfr14,Bfr15,Bfr18,Bfr19],[5,66868000,296748640,494477760,599,7445610,3263225,32747450,161434823,7500000,36235850,176434224,445804406,(-342028779),17442750,26906825,74790020,6425695]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr22,Bfr2,Bfr3,Bfr23,Bfr24,Bfr5,Bfr6,Bfr25,Bfr10,Bfr17,Bfr11,Bfr12,Bfr26,Bfr27,Bfr28],[36,481449600,125587800,193729140,339950434,903613088,4088358460,343091390,75891140,53608392,538488144,10396240,54000000,69332299,623666150,4120511280,(-767438395),46265004,13098980]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr2,Bfr5,Bfr6,Bfr29,Bfr8,Bfr9,Bfr30,Bfr31,Bfr32,Bfr17,Bfr33,Bfr11,Bfr26,Bfr27,Bfr34],[12,160483200,41862600,64576380,1359488848,17869464,179496048,1208574000,15939960,118664328,3820188,18000000,2610580,305265973,1190566812,302805900,(-537968005),15421668,1226574000]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr2,Bfr3,Bfr5,Bfr6,Bfr29,Bfr8,Bfr9,Bfr10,Bfr17,Bfr11,Bfr12,Bfr35,Bfr26,Bfr27,Bfr36],[4,53494400,13954200,21525460,143418032,356423508,5956488,59832016,13052900,26197960,24723700,6000000,3891791,88935300,402329154,32634646,(-81459135),5140556,1305290]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr37,Bfr2,Bfr3,Bfr5,Bfr6,Bfr29,Bfr8,Bfr9,Bfr31,Bfr17,Bfr11,Bfr12,Bfr26,Bfr27,Bfr38],[4,53494400,13954200,21525460,7576954,175523832,367375400,5956488,59832016,33158700,26197960,153146900,6000000,3891791,153146900,330540600,(-81459135),5140556,1305290]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr2,Bfr3,Bfr24,Bfr5,Bfr6,Bfr8,Bfr9,Bfr10,Bfr17,Bfr11,Bfr12,Bfr26,Bfr27,Bfr39,Bfr40],[4,53494400,13954200,21525460,143413240,382529308,4792,5956488,59832016,26197960,37762224,6000000,3891791,95454562,395809892,(-81459135),5140556,19576954,1305290]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr2,Bfr5,Bfr6,Bfr29,Bfr8,Bfr41,Bfr31,Bfr17,Bfr33,Bfr11,Bfr12,Bfr26,Bfr27,Bfr42,Bfr43],[340,4547024000,1186107000,1829664100,24967303712,506301480,5085721360,32096768320,583877770,1642948830,510000000,3297151775,29548641640,4865794420,5859867760,(-9890376015),436947260,407584604,593269908]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr2,Bfr23,Bfr5,Bfr6,Bfr29,Bfr41,Bfr10,Bfr17,Bfr11,Bfr12,Bfr26,Bfr27,Bfr44,Bfr42,Bfr45],[4,53494400,13954200,21525460,156470932,93370300,5956488,59832016,104423200,54902650,6000000,3891791,21670800,278329000,(-81459135),5140556,28704690,1305290,191264654]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr2,Bfr5,Bfr6,Bfr46,Bfr41,Bfr31,Bfr17,Bfr33,Bfr12,Bfr26,Bfr27,Bfr44,Bfr42,Bfr47,Bfr48],[4,53494400,13954200,21525460,304235732,5956488,59832016,323887500,76573450,6000000,3891791,43341600,278329000,(-81459135),5140556,50375490,1305290,154293646,98423200]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr2,Bfr3,Bfr5,Bfr6,Bfr46,Bfr41,Bfr31,Bfr12,Bfr26,Bfr27,Bfr44,Bfr49,Bfr50,Bfr47,Bfr51],[4,53494400,13954200,21525460,237398912,113293200,5956488,59832016,141146900,76573450,6000000,356646400,(-68406235),5140556,50375490,2610580,9161109,2396,6000000]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr37,Bfr2,Bfr3,Bfr5,Bfr6,Bfr29,Bfr8,Bfr9,Bfr31,Bfr11,Bfr12,Bfr26,Bfr27,Bfr42,Bfr52],[4,53494400,13954200,21525460,85894354,162470932,210740600,5956488,59832016,98423200,26197960,100935300,6000000,127041100,278329000,(-81459135),5140556,1305290,3891791]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr37,Bfr2,Bfr3,Bfr5,Bfr6,Bfr29,Bfr8,Bfr9,Bfr31,Bfr17,Bfr11,Bfr12,Bfr26,Bfr27,Bfr53],[4,53494400,13954200,21525460,59788554,149418032,262952200,5956488,59832016,85370300,26197960,100935300,6000000,3891791,127041100,304434800,(-81459135),5140556,1305290]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr2,Bfr3,Bfr23,Bfr5,Bfr8,Bfr9,Bfr10,Bfr32,Bfr17,Bfr11,Bfr12,Bfr26,Bfr18,Bfr19],[12,160483200,41862600,64576380,150922036,1186746624,7188,17869464,15939960,42829764,18000000,2610580,147275185,266798712,1226574000,(-231324505),179496048,15421668]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr2,Bfr3,Bfr23,Bfr5,Bfr6,Bfr8,Bfr9,Bfr10,Bfr32,Bfr17,Bfr11,Bfr12,Bfr54,Bfr19],[12,160483200,41862600,64576380,150922036,1186746624,7188,17869464,179496048,15939960,42829764,18000000,2610580,199103642,266798712,1226574000,231324505,15421668]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr2,Bfr5,Bfr6,Bfr7,Bfr10,Bfr17,Bfr62,Bfr63,Bfr64,Bfr27,Bfr65,Bfr66,Bfr67,Bfr68,Bfr69],[2,26747200,6977100,297021458,2978244,29916008,1305290,3000000,103,1198,28021045,10762730,2570278,248895452,299999800,50375490,13098980,178323200]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr37,Bfr3,Bfr55,Bfr70,Bfr6,Bfr7,Bfr31,Bfr17,Bfr33,Bfr71,Bfr63,Bfr64,Bfr27,Bfr67,Bfr68,Bfr72],[2,26747200,6977100,169551377,277137575,121470081,124448325,29916008,1305290,3000000,103,79344075,3000000,28021045,10762730,2570278,50375490,13098980,201021775]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr2,Bfr73,Bfr5,Bfr6,Bfr7,Bfr8,Bfr10,Bfr17,Bfr62,Bfr63,Bfr64,Bfr27,Bfr66,Bfr67,Bfr45],[2,26747200,6977100,48126006,178323200,2978244,29916008,1305290,13098980,3000000,103,70573450,28021045,10762730,2570278,299999800,76573450,248895452]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr2,Bfr5,Bfr6,Bfr7,Bfr8,Bfr31,Bfr17,Bfr63,Bfr64,Bfr27,Bfr65,Bfr66,Bfr67,Bfr34,Bfr74,Bfr47],[2,26747200,6977100,297022656,2978244,29916008,1305290,13098980,178323200,103,28021045,10762730,2570278,427219850,299999800,76573450,178323200,175323200,178324398]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr2,Bfr5,Bfr6,Bfr7,Bfr8,Bfr17,Bfr62,Bfr63,Bfr64,Bfr27,Bfr65,Bfr66,Bfr67,Bfr75,Bfr69],[2,26747200,6977100,297021458,2978244,29916008,1305290,13098980,103,1198,28021045,10762730,2570278,248895452,299999800,76573450,3000000,178323200]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr3,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr17,Bfr33,Bfr63,Bfr64,Bfr27,Bfr67,Bfr75,Bfr72,Bfr76],[6,80241600,20931300,2042272364,539961620,548896352,89748024,3915870,39296940,309,746686356,84063135,32288190,7710834,229720350,9000000,760616702,351102754]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr37,Bfr2,Bfr5,Bfr6,Bfr7,Bfr8,Bfr17,Bfr63,Bfr64,Bfr27,Bfr66,Bfr67,Bfr75,Bfr72,Bfr77],[2,26747200,6977100,248895452,297022656,2978244,29916008,1305290,13098980,103,28021045,10762730,2570278,299999800,76573450,3000000,70573450,248896650]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr37,Bfr2,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr31,Bfr17,Bfr63,Bfr64,Bfr27,Bfr66,Bfr67,Bfr78,Bfr39],[12,160483200,41862600,1493372712,748066200,332776936,350646400,179496048,7831740,78593880,18000000,202522393,370648045,64576380,15421668,397413200,459440700,1602174200,810087100]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr37,Bfr2,Bfr55,Bfr70,Bfr6,Bfr8,Bfr31,Bfr17,Bfr63,Bfr64,Bfr27,Bfr66,Bfr67,Bfr78,Bfr39,Bfr38],[2,26747200,6977100,245632227,90740160,57638306,60616550,29916008,13098980,3000000,34297603,62318545,10762730,2570278,57533600,76573450,290959350,137190000,652645]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr37,Bfr2,Bfr55,Bfr70,Bfr6,Bfr8,Bfr31,Bfr17,Bfr63,Bfr64,Bfr27,Bfr66,Bfr67,Bfr78,Bfr39,Bfr42],[12,160483200,41862600,1473793362,505282260,358882736,376752200,179496048,78593880,18000000,228628193,396753845,64576380,15421668,292990000,459440700,1811020600,757875500,3915870]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr37,Bfr2,Bfr55,Bfr70,Bfr6,Bfr8,Bfr31,Bfr17,Bfr63,Bfr64,Bfr27,Bfr66,Bfr67,Bfr78,Bfr39,Bfr53],[6,80241600,20931300,736896681,233061780,185967818,194902550,89748024,39296940,9000000,115945709,200008535,32288190,7710834,120389200,229720350,898983850,385464200,1957935]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr37,Bfr2,Bfr5,Bfr6,Bfr80,Bfr31,Bfr17,Bfr63,Bfr64,Bfr27,Bfr65,Bfr66,Bfr81,Bfr82,Bfr28,Bfr83],[2,26747200,6977100,197901352,40382056,2978244,29916008,256640600,3000000,103,28021045,10762730,2570278,44467650,299999800,172327570,9526450,1305290,10396240]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr37,Bfr2,Bfr5,Bfr6,Bfr7,Bfr80,Bfr31,Bfr17,Bfr63,Bfr64,Bfr27,Bfr65,Bfr66,Bfr81,Bfr82,Bfr68],[2,26747200,6977100,178322002,118699456,2978244,29916008,1305290,178323200,3000000,103,28021045,10762730,2570278,70573450,299999800,127947710,3000000,13098980]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr2,Bfr5,Bfr6,Bfr7,Bfr8,Bfr10,Bfr17,Bfr84,Bfr62,Bfr63,Bfr64,Bfr27,Bfr85,Bfr67,Bfr86],[2,26747200,6977100,48126006,2978244,29916008,1305290,13098980,3000000,103,178323200,70573450,28021045,10762730,2570278,(-56646600),76573450,248895452]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr37,Bfr2,Bfr5,Bfr7,Bfr41,Bfr80,Bfr10,Bfr17,Bfr33,Bfr84,Bfr62,Bfr63,Bfr18,Bfr19],[2,26747200,6977100,10762730,204791072,92230386,2978244,1305290,13098980,50375490,3000000,14012825,44104380,127947710,70573450,28021045,29916008,2570278]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr21,Bfr37,Bfr2,Bfr5,Bfr6,Bfr7,Bfr41,Bfr80,Bfr10,Bfr17,Bfr33,Bfr84,Bfr62,Bfr87,Bfr88],[2,26747200,6977100,10762730,204791072,92230386,2978244,29916008,1305290,13098980,50375490,3000000,12117862,44104380,127947710,70573450,28021045,2570278]⟩,⟨[Bfr313,Bfr1,Bfr20,Bfr2,Bfr5,Bfr6,Bfr7,Bfr8,Bfr31,Bfr17,Bfr63,Bfr64,Bfr27,Bfr65,Bfr66,Bfr67,Bfr34,Bfr74,Bfr47],[4,21836608,1436528,70078936,4056700,10492296,989444,13890396,20479648,345,8476445,44756,1748704,74865076,65818144,33905780,20479648,20479648,20482052]⟩,⟨[Bfr323,Bfr8,Bfr275,Bfr276,Bfr37,Bfr2,Bfr3,Bfr24,Bfr55,Bfr70,Bfr7,Bfr1,Bfr270,Bfr93,Bfr278,Bfr324,Bfr94,Bfr325,Bfr326],[30,163774560,10773960,335670,112031580,219124428,40318826,98531032,81872364,112297614,78692220,7420830,104177970,84764450,35623584,125760564,17749467,13115280,183295482]⟩]
private theorem Bfrk12:FQ.allOk 18 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr323,Bfr8,Bfr275,Bfr276,Bfr37,Bfr2,Bfr3,Bfr24,Bfr55,Bfr70,Bfr7,Bfr1,Bfr270,Bfr93,Bfr278,Bfr324,Bfr327,Bfr328,Bfr326],[30,163774560,10773960,335670,112031580,219124428,40318826,98531032,81872364,112297614,78692220,7420830,104177970,84764450,17874117,125760564,17749467,13115280,183295482]⟩,⟨[Bfr323,Bfr275,Bfr276,Bfr2,Bfr90,Bfr5,Bfr7,Bfr277,Bfr282,Bfr30,Bfr93,Bfr333,Bfr278,Bfr171,Bfr334,Bfr335,Bfr103,Bfr336,Bfr328],[1,359132,11189,25269554,13986563,1014175,2623074,247361,3472599,789164,247361,5459152,1778855,1431448,2568528,4918473,8088244,1774700,437176]⟩,⟨[Bfr320,Bfr270,Bfr37,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr9,Bfr306,Bfr30,Bfr271,Bfr321,Bfr105,Bfr342,Bfr343,Bfr344,Bfr345,Bfr346],[6,32754912,22406316,19385488,4154774,10239824,15738444,1484166,48580438,20835594,57767920,38168415,74030908,(-10239824),2154792,67134,28327321,2623056,30549247]⟩,⟨[Bfr320,Bfr270,Bfr37,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr9,Bfr306,Bfr30,Bfr271,Bfr321,Bfr105,Bfr350,Bfr351,Bfr6,Bfr352,Bfr346],[6,32754912,22406316,19385488,4154774,10239824,15738444,1484166,48580438,20835594,57767920,17241998,74030908,(-10239824),30549247,2154792,67134,2623056,30549247]⟩,⟨[Bfr320,Bfr270,Bfr37,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr9,Bfr306,Bfr30,Bfr271,Bfr321,Bfr105,Bfr342,Bfr343,Bfr355,Bfr356,Bfr346],[6,32754912,22406316,19385488,4154774,10239824,15738444,1484166,48580438,20835594,57767920,5121277,74030908,(-10239824),2154792,67134,28327321,2623056,30549247]⟩,⟨[Bfr320,Bfr37,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr24,Bfr9,Bfr30,Bfr329,Bfr271,Bfr105,Bfr342,Bfr343,Bfr364,Bfr365,Bfr346,Bfr366],[6,22406316,19385488,4154774,10239824,15738444,1484166,20835594,6909250,57767920,32754912,6466981,(-10239824),2154792,67134,14460984,2623056,30549247,23081209]⟩,⟨[Bfr320,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr24,Bfr306,Bfr118,Bfr271,Bfr105,Bfr135,Bfr343,Bfr364,Bfr365,Bfr346,Bfr367,Bfr368,Bfr369],[6,48269448,4154774,10239824,15738444,1484166,6609417,14226177,22406316,18295476,(-10239824),28883960,67134,14460984,2623056,4904109,2154792,409137,(-32754912)]⟩,⟨[Bfr320,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr24,Bfr306,Bfr118,Bfr329,Bfr271,Bfr105,Bfr135,Bfr343,Bfr365,Bfr346,Bfr367,Bfr368,Bfr370],[6,48269448,4154774,10239824,15738444,1484166,6609417,14226177,22406316,32754912,1548,(-10239824),28883960,67134,2623056,4904109,2154792,409137,(-14460984)]⟩,⟨[Bfr320,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr46,Bfr306,Bfr118,Bfr329,Bfr271,Bfr105,Bfr135,Bfr343,Bfr365,Bfr346,Bfr367,Bfr368,Bfr371],[6,61488282,4154774,10239824,15738444,1484166,13218834,20835594,9187482,18293928,28923516,(-10239824),28883960,67134,2623056,4904109,2154792,409137,14460984]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr3,Bfr55,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr324,Bfr171,Bfr148,Bfr372,Bfr373,Bfr374,Bfr6,Bfr328],[6,32754912,67134,37491510,53113042,15738444,1484166,11350977,9484617,10629812,2179722,32291636,7192730,29599046,17848808,(-40228858),7119655,2154792,2623056]⟩,⟨[Bfr323,Bfr8,Bfr275,Bfr276,Bfr22,Bfr2,Bfr3,Bfr55,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr324,Bfr148,Bfr373,Bfr375,Bfr349],[10,54591520,3591320,111890,88678,35608938,8850748,64723326,26230740,2473610,27842699,6883291,23665956,20355621,41920188,37432538,(-61098494),5916489,4371760]⟩,⟨[Bfr323,Bfr8,Bfr22,Bfr2,Bfr3,Bfr55,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr324,Bfr148,Bfr373,Bfr376,Bfr6,Bfr315,Bfr377],[10,54591520,88678,35608938,8850748,64723326,26230740,2473610,27842699,6883291,23665956,31257622,41920188,37432538,(-61098494),5916489,3591320,111890,4371760]⟩,⟨[Bfr323,Bfr8,Bfr275,Bfr22,Bfr2,Bfr3,Bfr55,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr324,Bfr148,Bfr373,Bfr378,Bfr14,Bfr340],[10,54591520,3591320,88678,35608938,8850748,64723326,26230740,2473610,27842699,6883291,23665956,2903,41920188,37432538,(-61098494),5916489,111890,4371760]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr2,Bfr5,Bfr7,Bfr277,Bfr30,Bfr93,Bfr278,Bfr171,Bfr379,Bfr373,Bfr195,Bfr380,Bfr381,Bfr6,Bfr328,Bfr281],[162,884382624,1812618,13668435,164296350,424937988,8819091,173550534,295699882,97714440,389935480,829819966,2358846062,451612234,2698896420,(-537528528),58179384,70822512,31253391]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr2,Bfr5,Bfr7,Bfr282,Bfr379,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr384,Bfr66,Bfr385,Bfr386,Bfr387],[78,425813856,872742,272596428,79105650,204599772,330581355,229588502,583083316,873971664,(-180052586),28012296,34099728,59718633,9647079,1283453808,101631881,100521099,36605929]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr282,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr192,Bfr384,Bfr66,Bfr385,Bfr300],[16,87346432,179024,85152920,55917216,16226800,41969184,67811560,7087508,142617896,(-19432531),5746112,6994816,12249976,70642616,1978888,192629960,83343988,68349654]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr22,Bfr2,Bfr5,Bfr7,Bfr282,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr188,Bfr384,Bfr66,Bfr167,Bfr402],[2,10918304,22378,4536898,24650306,2028350,5246148,8476445,4427584,24910528,(-5033566),718264,874352,1531247,8830327,247361,32909072,7083291,6876353]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr22,Bfr2,Bfr5,Bfr7,Bfr282,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr188,Bfr384,Bfr66,Bfr301,Bfr407],[4,21836608,44756,9073796,49300612,4056700,10492296,16952890,1771877,35654474,(-10067132),1436528,1748704,3062494,17660654,494722,65818144,14166582,20835997]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr24,Bfr5,Bfr7,Bfr282,Bfr379,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr188,Bfr66,Bfr412,Bfr413,Bfr414],[24,131019648,268536,380635348,24340200,62953776,101717340,140157872,339516181,311065194,(-62425935),8619168,10492224,18374964,41519810,394908864,131332251,126825852,5936664]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr90,Bfr24,Bfr5,Bfr7,Bfr282,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr192,Bfr384,Bfr66,Bfr417,Bfr47],[2,10918304,22378,7176930,14166582,2028350,5246148,8476445,4220646,24910528,(-5033566),718264,874352,1531247,15913618,247361,9818524,413876,23944588]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr2,Bfr24,Bfr5,Bfr7,Bfr282,Bfr379,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr188,Bfr384,Bfr66,Bfr422],[18,98264736,201402,12652872,55282688,18255150,47215332,76288005,69733294,178694030,222953124,(-45302094),6464376,7869168,13781223,2514346,2226249,296181648,1241628]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr2,Bfr5,Bfr7,Bfr282,Bfr379,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr192,Bfr384,Bfr66,Bfr235,Bfr423],[26,141937952,290914,90865476,26368550,68199924,110193785,72834618,219092792,268171390,(-56158779),9337432,11366576,19906211,5542324,3215693,422275612,37110316,87395402]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr270,Bfr278,Bfr373,Bfr195,Bfr380,Bfr381,Bfr6,Bfr328,Bfr384,Bfr85,Bfr196,Bfr67],[6,32754912,67134,22406316,26623940,6085050,15738444,20835594,413876,13075814,47326978,74317708,(-15100698),2154792,2623056,742083,(-90580696),5654984,50858670]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr37,Bfr2,Bfr24,Bfr5,Bfr7,Bfr282,Bfr324,Bfr373,Bfr381,Bfr6,Bfr328,Bfr284,Bfr424,Bfr66,Bfr228,Bfr229],[14,76428128,156646,224605046,241813222,76235856,14198450,36723036,59335115,74714732,(-93551126),6279776,5027848,6120464,10718729,1731527,264994044,269121514,103062562]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr282,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr424,Bfr66,Bfr228,Bfr231,Bfr300],[2,10918304,22378,10304762,34544746,2028350,5246148,8476445,(-2473610),11108140,3619820,718264,874352,1531247,247361,37856292,27555094,7058450,38117928]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr282,Bfr379,Bfr425,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr424,Bfr66,Bfr235,Bfr236],[38,207447776,425182,906915048,132803388,38538650,99676812,161052455,94784922,47838404,117265768,(-36298710),13647016,16612688,29093693,4699859,719269548,237356176,292763398]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr282,Bfr379,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr424,Bfr66,Bfr238,Bfr239],[6,32754912,67134,3359192,20968956,6085050,15738444,25429335,27555094,68392940,74731584,(-15100698),2154792,2623056,4593741,742083,113568876,7472326,6851512]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr282,Bfr379,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr424,Bfr66,Bfr422,Bfr248],[6,32754912,67134,3359192,20968956,6085050,15738444,25429335,27555094,64656777,67259258,(-15100698),2154792,2623056,4593741,742083,113568876,7472326,10587675]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr282,Bfr379,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr424,Bfr66,Bfr210,Bfr426],[6,32754912,67134,3359192,20968956,6085050,15738444,25429335,27555094,68392940,74731584,(-15100698),2154792,2623056,4593741,742083,113568876,7472326,620814]⟩,⟨[Bfr323,Bfr8,Bfr276,Bfr22,Bfr3,Bfr5,Bfr7,Bfr282,Bfr278,Bfr171,Bfr379,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr262,Bfr427],[2,10918304,22378,8002168,3901496,2028350,5246148,8476445,1787032,36810568,20486958,51928814,37965156,(-7507176),718264,874352,1531247,12005670,494722]⟩,⟨[Bfr323,Bfr8,Bfr275,Bfr276,Bfr37,Bfr3,Bfr5,Bfr7,Bfr270,Bfr277,Bfr282,Bfr93,Bfr278,Bfr379,Bfr373,Bfr195,Bfr380,Bfr428,Bfr328],[6,32754912,2154792,67134,9139870,8386416,6085050,15738444,13502199,1484166,7333395,12063960,5938952,11782280,24767046,23762418,50571052,10648200,2623056]⟩,⟨[Bfr323,Bfr8,Bfr275,Bfr276,Bfr37,Bfr3,Bfr5,Bfr7,Bfr270,Bfr277,Bfr282,Bfr93,Bfr278,Bfr379,Bfr373,Bfr195,Bfr380,Bfr328,Bfr429],[6,32754912,2154792,67134,9139870,8386416,6085050,15738444,13502199,1484166,7333395,12063960,16587152,11782280,24767046,23762418,50571052,2623056,10648200]⟩]
private theorem Bfrk13:FQ.allOk 18 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr323,Bfr275,Bfr276,Bfr37,Bfr2,Bfr55,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr379,Bfr148,Bfr373,Bfr195,Bfr430,Bfr431,Bfr280],[14,5027848,156646,9149814,81214702,57480318,36723036,3463054,41635003,6981383,34902488,152056884,7292206,35839384,(-48865254),13025870,(-90939940),(-76428128),6120464]⟩,⟨[Bfr323,Bfr275,Bfr276,Bfr37,Bfr2,Bfr55,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr333,Bfr278,Bfr379,Bfr148,Bfr373,Bfr195,Bfr432,Bfr280],[14,5027848,156646,9149814,81214702,57480318,36723036,3463054,41635003,6981383,34902488,76428128,166568696,7292206,35839384,(-48865254),13025870,(-90939940),6120464]⟩,⟨[Bfr323,Bfr275,Bfr276,Bfr37,Bfr2,Bfr55,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr379,Bfr148,Bfr373,Bfr195,Bfr368,Bfr433,Bfr280],[14,5027848,156646,9149814,81214702,57480318,36723036,3463054,41635003,6981383,34902488,333936764,7292206,35839384,(-48865254),13025870,14511812,76428128,6120464]⟩,⟨[Bfr447,Bfr8,Bfr275,Bfr276,Bfr37,Bfr2,Bfr24,Bfr55,Bfr70,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr324,Bfr94,Bfr325,Bfr326],[20,101770280,8134640,1651420,74348280,147550704,92084564,53405012,74604892,49246000,4943960,30975668,39554952,30454332,23788832,84471912,11983501,8207600,122538896]⟩,⟨[Bfr447,Bfr8,Bfr275,Bfr276,Bfr37,Bfr2,Bfr24,Bfr55,Bfr70,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr324,Bfr327,Bfr328,Bfr326],[20,101770280,8134640,1651420,74348280,147550704,92084564,53405012,74604892,49246000,4943960,30975668,39554952,30454332,11805331,84471912,11983501,8207600,122538896]⟩,⟨[Bfr447,Bfr275,Bfr276,Bfr2,Bfr90,Bfr5,Bfr7,Bfr277,Bfr282,Bfr30,Bfr93,Bfr333,Bfr278,Bfr171,Bfr334,Bfr335,Bfr103,Bfr336,Bfr328],[4,1626928,330284,101250580,57378604,4239976,9849200,988792,14106124,2915956,988792,20354056,7005739,4491428,11767120,18372292,32120660,7041373,1641520]⟩,⟨[Bfr446,Bfr270,Bfr37,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr24,Bfr9,Bfr30,Bfr271,Bfr321,Bfr105,Bfr342,Bfr343,Bfr344,Bfr345,Bfr346],[3,15265542,11152242,9878716,1883807,5063789,7386900,741594,10579593,3504994,29075929,19151211,37178566,(-5063789),1220196,247713,13849453,1231140,15317362]⟩,⟨[Bfr446,Bfr270,Bfr37,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr24,Bfr9,Bfr30,Bfr271,Bfr321,Bfr105,Bfr350,Bfr351,Bfr6,Bfr352,Bfr346],[3,15265542,11152242,9878716,1883807,5063789,7386900,741594,10579593,3504994,29075929,8984234,37178566,(-5063789),15317362,1220196,247713,1231140,15317362]⟩,⟨[Bfr446,Bfr270,Bfr37,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr24,Bfr9,Bfr30,Bfr271,Bfr321,Bfr105,Bfr342,Bfr343,Bfr355,Bfr356,Bfr346],[3,15265542,11152242,9878716,1883807,5063789,7386900,741594,10579593,3504994,29075929,2532565,37178566,(-5063789),1220196,247713,13849453,1231140,15317362]⟩,⟨[Bfr446,Bfr37,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr24,Bfr9,Bfr30,Bfr329,Bfr271,Bfr105,Bfr342,Bfr343,Bfr364,Bfr365,Bfr346,Bfr366],[3,11152242,9878716,1883807,5063789,7386900,741594,10579593,3504994,29075929,15265542,3272281,(-5063789),1220196,247713,6895416,1231140,15317362,11387173]⟩,⟨[Bfr446,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr24,Bfr306,Bfr118,Bfr271,Bfr105,Bfr135,Bfr343,Bfr364,Bfr365,Bfr346,Bfr367,Bfr368,Bfr369],[12,97666722,7535228,20255156,29547600,2966376,13480986,28837386,44608968,33483384,(-20255156),58151858,990852,27581664,4924560,9889035,4880784,950937,(-61062168)]⟩,⟨[Bfr446,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr24,Bfr306,Bfr118,Bfr329,Bfr271,Bfr105,Bfr135,Bfr343,Bfr365,Bfr346,Bfr367,Bfr368,Bfr370],[12,97666722,7535228,20255156,29547600,2966376,13480986,28837386,44608968,61062168,2880,(-20255156),58151858,990852,4924560,9889035,4880784,950937,(-27581664)]⟩,⟨[Bfr446,Bfr2,Bfr55,Bfr70,Bfr1,Bfr8,Bfr46,Bfr306,Bfr118,Bfr329,Bfr271,Bfr105,Bfr135,Bfr343,Bfr365,Bfr346,Bfr367,Bfr368,Bfr371],[12,124628694,7535228,20255156,29547600,2966376,26961972,42318372,17646996,33480504,55166208,(-20255156),58151858,990852,4924560,9889035,4880784,950937,27581664]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr3,Bfr55,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr324,Bfr171,Bfr148,Bfr372,Bfr373,Bfr374,Bfr6,Bfr328],[4,20354056,330284,25507984,35362304,9849200,988792,7778914,6327210,7146720,1591294,21774544,4931484,19801140,12200404,(-26947860),4836781,1626928,1641520]⟩,⟨[Bfr447,Bfr8,Bfr275,Bfr276,Bfr22,Bfr2,Bfr3,Bfr55,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr324,Bfr148,Bfr373,Bfr375,Bfr349],[20,101770280,8134640,1651420,256612,72945812,17479672,128009904,49246000,4943960,57195176,13335444,47934004,37083929,84471912,74604892,(-122538896),11983501,8207600]⟩,⟨[Bfr447,Bfr8,Bfr22,Bfr2,Bfr3,Bfr55,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr324,Bfr148,Bfr373,Bfr376,Bfr6,Bfr315,Bfr377],[20,101770280,256612,72945812,17479672,128009904,49246000,4943960,57195176,13335444,47934004,59509288,84471912,74604892,(-122538896),11983501,8134640,1651420,8207600]⟩,⟨[Bfr447,Bfr8,Bfr275,Bfr22,Bfr2,Bfr3,Bfr55,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr324,Bfr148,Bfr373,Bfr378,Bfr14,Bfr340],[20,101770280,8134640,256612,72945812,17479672,128009904,49246000,4943960,57195176,13335444,47934004,4567,84471912,74604892,(-122538896),11983501,1651420,8207600]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr2,Bfr5,Bfr7,Bfr277,Bfr30,Bfr93,Bfr278,Bfr171,Bfr379,Bfr373,Bfr195,Bfr380,Bfr381,Bfr6,Bfr328,Bfr281],[972,4946035608,80259012,138522870,1030314168,2393355600,49843782,1003663668,1792330844,601700634,2402049236,5013368492,14249781784,2696306948,16251535368,(-3234515031),395343504,398889360,190432674]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr2,Bfr5,Bfr7,Bfr282,Bfr379,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr384,Bfr66,Bfr385,Bfr386,Bfr387],[78,396904092,6440538,276537924,82679532,192059400,332422155,228065734,576759974,867619944,(-178759810),31725096,32009640,57352737,9640722,1282608210,102534328,101310120,36969146]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr282,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr192,Bfr384,Bfr66,Bfr385,Bfr300],[16,81416224,1321136,86131192,56725728,16959904,39396800,68189160,6449556,141383816,(-19155907),6507712,6566080,11764664,70174072,1977584,192925048,83500356,68487126]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr22,Bfr2,Bfr5,Bfr7,Bfr282,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr188,Bfr384,Bfr66,Bfr167,Bfr402],[4,20354056,330284,9337004,49268468,4239976,9849200,17047290,8707815,49536806,(-10007749),1626928,1641520,2941166,17543518,494396,65774780,14190852,13779663]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr37,Bfr3,Bfr24,Bfr5,Bfr7,Bfr282,Bfr373,Bfr195,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr450,Bfr413,Bfr414],[6,30531084,495426,32799496,321536430,74666916,6359964,14773800,25570935,(-26480266),105049650,102089544,(-19642346),2440392,2462280,4411749,106868312,48186650,1483188]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr90,Bfr24,Bfr5,Bfr7,Bfr282,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr192,Bfr384,Bfr66,Bfr417,Bfr47],[4,20354056,330284,14200272,28381704,4239976,9849200,17047290,8296626,49536806,(-10007749),1626928,1641520,2941166,31734370,494396,19840138,822378,47776706]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr2,Bfr24,Bfr5,Bfr7,Bfr282,Bfr379,Bfr373,Bfr195,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr384,Bfr66,Bfr422],[4,20354056,330284,2938568,11242864,4239976,9849200,17047290,14869656,38310064,1720932,49262680,(-10007749),1626928,1641520,2941166,494396,58891052,274126]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr2,Bfr5,Bfr7,Bfr282,Bfr379,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr192,Bfr384,Bfr66,Bfr235,Bfr423],[26,132301364,2146846,92179308,27559844,64019800,110807385,72375858,217363988,265936630,(-55708267),10575032,10669880,19117579,5469080,3213574,422066990,37368406,88075558]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr22,Bfr2,Bfr5,Bfr7,Bfr282,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr188,Bfr384,Bfr66,Bfr301,Bfr451],[4,20354056,330284,9337004,49268468,4239976,9849200,17047290,22487478,35345954,(-10007749),1626928,1641520,2941166,17543518,494396,65774780,14190852,41750178]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr270,Bfr278,Bfr373,Bfr195,Bfr380,Bfr381,Bfr6,Bfr328,Bfr384,Bfr85,Bfr196,Bfr67],[4,20354056,330284,14869656,17808224,4239976,9849200,14106124,274126,8570752,31460244,49262680,(-10007749),1626928,1641520,494396,(-60066196),3626792,34094580]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr37,Bfr2,Bfr24,Bfr5,Bfr7,Bfr282,Bfr324,Bfr373,Bfr381,Bfr6,Bfr328,Bfr284,Bfr424,Bfr66,Bfr228,Bfr229],[14,71239196,1155994,224081394,241655078,76468874,14839916,34472200,59665515,75121352,(-93772734),6389574,5694248,5745320,10294081,1730386,264819450,268488940,102822158]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr282,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr424,Bfr66,Bfr228,Bfr231,Bfr300],[4,20354056,330284,20326756,69044308,4239976,9849200,17047290,(-4943960),22233256,7287655,1626928,1641520,2941166,494396,75662700,54862876,14318740,76468874]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr282,Bfr379,Bfr425,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr424,Bfr66,Bfr235,Bfr236],[38,193363532,3137698,912274080,134723604,40279772,93567400,161949255,95293654,47063272,112229644,(-35345280),15455816,15594440,27941077,4696762,718795650,238913342,294735382]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr282,Bfr379,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr424,Bfr66,Bfr238,Bfr239],[12,61062168,990852,6117392,42544296,12719928,29547600,51141870,54862876,135849197,148610418,(-30023247),4880784,4924560,8823498,1483188,226988100,15141118,13907551]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr282,Bfr379,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr424,Bfr66,Bfr422,Bfr248],[12,61062168,990852,6117392,42544296,12719928,29547600,51141870,54862876,128278638,133469300,(-30023247),4880784,4924560,8823498,1483188,226988100,15141118,21478110]⟩]
private theorem Bfrk14:FQ.allOk 18 Bfrc14=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc15:List FQ.C:=[⟨[Bfr447,Bfr8,Bfr276,Bfr37,Bfr2,Bfr5,Bfr7,Bfr282,Bfr379,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr424,Bfr66,Bfr210,Bfr426],[12,61062168,990852,6117392,42544296,12719928,29547600,51141870,54862876,135849197,148610418,(-30023247),4880784,4924560,8823498,1483188,226988100,15141118,1233567]⟩,⟨[Bfr447,Bfr8,Bfr276,Bfr22,Bfr3,Bfr5,Bfr7,Bfr282,Bfr278,Bfr171,Bfr379,Bfr373,Bfr380,Bfr381,Bfr6,Bfr328,Bfr284,Bfr262,Bfr427],[12,61062168,990852,48367384,24026364,12719928,29547600,51141870,10710298,221350704,123052036,311368008,226891400,(-44855127),4880784,4924560,8823498,72619980,2966376]⟩,⟨[Bfr447,Bfr8,Bfr275,Bfr276,Bfr37,Bfr3,Bfr5,Bfr7,Bfr270,Bfr277,Bfr282,Bfr93,Bfr278,Bfr379,Bfr373,Bfr195,Bfr380,Bfr428,Bfr328],[4,20354056,1626928,330284,5960560,4952444,4239976,9849200,9431854,988792,4674270,8248680,3710987,7920304,16501024,15619636,33442008,7041373,1641520]⟩,⟨[Bfr447,Bfr8,Bfr275,Bfr276,Bfr37,Bfr3,Bfr5,Bfr7,Bfr270,Bfr277,Bfr282,Bfr93,Bfr278,Bfr379,Bfr373,Bfr195,Bfr380,Bfr328,Bfr429],[4,20354056,1626928,330284,5960560,4952444,4239976,9849200,9431854,988792,4674270,8248680,10752360,7920304,16501024,15619636,33442008,1641520,7041373]⟩,⟨[Bfr447,Bfr275,Bfr276,Bfr37,Bfr2,Bfr55,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr379,Bfr148,Bfr373,Bfr195,Bfr430,Bfr431,Bfr280],[6,2440392,495426,3967288,35514816,24022770,14773800,1483188,18282246,2876940,15129330,60117748,3145829,15191367,(-20883210),5691843,(-36699056),(-30531084),2462280]⟩,⟨[Bfr447,Bfr275,Bfr276,Bfr37,Bfr2,Bfr55,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr333,Bfr278,Bfr379,Bfr148,Bfr373,Bfr195,Bfr432,Bfr280],[6,2440392,495426,3967288,35514816,24022770,14773800,1483188,18282246,2876940,15129330,30531084,66285720,3145829,15191367,(-20883210),5691843,(-36699056),2462280]⟩,⟨[Bfr447,Bfr275,Bfr276,Bfr37,Bfr2,Bfr55,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr379,Bfr148,Bfr373,Bfr195,Bfr368,Bfr433,Bfr280],[6,2440392,495426,3967288,35514816,24022770,14773800,1483188,18282246,2876940,15129330,133515860,3145829,15191367,(-20883210),5691843,6167972,30531084,2462280]⟩]
private theorem Bfrk15:FQ.allOk 18 Bfrc15=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc16:List FQ.C:=[⟨[Bfr89,Bfr1,Bfr20,Bfr21,Bfr37,Bfr2,Bfr90,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr41,Bfr80,Bfr10,Bfr17,Bfr91,Bfr88,Bfr92],[1,13373600,3488550,5381365,124447676,71775200,66978440,19266243,20755365,14958004,652645,853880,5695610,26895505,1500000,40746744,62708858,1285139,56042090]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr21,Bfr37,Bfr2,Bfr3,Bfr24,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr93,Bfr10,Bfr17,Bfr91,Bfr94,Bfr88,Bfr95],[12,160483200,41862600,64576380,1493372112,262013940,403803380,314905360,494794356,512663820,179496048,7831740,78593880,153146900,18000000,80055288,343600656,51113205,15421668,468052260]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr21,Bfr37,Bfr2,Bfr90,Bfr55,Bfr70,Bfr6,Bfr7,Bfr41,Bfr30,Bfr10,Bfr17,Bfr91,Bfr96,Bfr19,Bfr92],[12,160483200,41862600,64576380,1493372112,21139360,71160260,338776936,356646400,179496048,7831740,78593880,302252940,18000000,704124968,967670336,26895505,15421668,780087100]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr21,Bfr37,Bfr2,Bfr3,Bfr24,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr93,Bfr10,Bfr17,Bfr91,Bfr97,Bfr19,Bfr95],[12,160483200,41862600,64576380,1493372112,262013940,403803380,314905360,494794356,512663820,179496048,7831740,78593880,153146900,18000000,28942083,343600656,51113205,15421668,468052260]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr2,Bfr90,Bfr55,Bfr70,Bfr6,Bfr7,Bfr41,Bfr30,Bfr10,Bfr17,Bfr91,Bfr98,Bfr14,Bfr19,Bfr92],[12,160483200,64576380,1493372112,21139360,71160260,338776936,356646400,179496048,7831740,78593880,302252940,18000000,799778578,967670336,(-26895505),41862600,15421668,780087100]⟩,⟨[Bfr89,Bfr21,Bfr37,Bfr2,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr9,Bfr93,Bfr10,Bfr99,Bfr17,Bfr100,Bfr101,Bfr98,Bfr14,Bfr19,Bfr95],[8,43050920,671997852,342703912,252085102,198692624,119664032,5221160,52395920,125726864,144006888,12000000,106988800,13127652,65305454,258278102,(-4813431),27908400,10281112,144006888]⟩,⟨[Bfr89,Bfr20,Bfr21,Bfr37,Bfr2,Bfr90,Bfr5,Bfr6,Bfr7,Bfr41,Bfr30,Bfr10,Bfr99,Bfr17,Bfr100,Bfr102,Bfr103,Bfr104,Bfr19],[4,13954200,21525460,494930716,1073274016,487808668,3096500,59832016,2610580,26197960,100750980,6000000,53494400,59585867,2859988,144006888,345206448,66976241,5140556]⟩,⟨[Bfr89,Bfr1,Bfr3,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr9,Bfr118,Bfr10,Bfr17,Bfr105,Bfr119,Bfr120,Bfr121,Bfr122,Bfr76,Bfr59],[1,13373600,206643904,87671829,89160951,14958004,652645,6549490,86160951,124447676,1500000,58,(-68405586),49375322,3488550,5381365,1285139,178321253,241930079]⟩,⟨[Bfr89,Bfr1,Bfr37,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr46,Bfr10,Bfr17,Bfr105,Bfr119,Bfr120,Bfr121,Bfr122,Bfr66,Bfr67,Bfr123],[3,40120800,178321253,84694234,89161600,44874012,1957935,19648470,195021775,4500000,174,(-26895505),148125966,10465650,16144095,3855417,93353300,114860175,182516550]⟩,⟨[Bfr89,Bfr1,Bfr37,Bfr5,Bfr6,Bfr7,Bfr80,Bfr31,Bfr17,Bfr105,Bfr119,Bfr120,Bfr121,Bfr122,Bfr66,Bfr76,Bfr81,Bfr124,Bfr82,Bfr125],[1,13373600,124447676,1489122,14958004,652645,113224603,1500000,58,20755365,49375322,3488550,5381365,1285139,149999900,24063003,74937878,6549490,1500000,35286725]⟩,⟨[Bfr89,Bfr1,Bfr37,Bfr2,Bfr5,Bfr6,Bfr7,Bfr46,Bfr41,Bfr118,Bfr10,Bfr17,Bfr105,Bfr119,Bfr120,Bfr121,Bfr122,Bfr66,Bfr77],[1,13373600,89160951,123323583,1489122,14958004,652645,10098980,6549490,25187745,1500000,58,20755365,49375322,3488550,5381365,1285139,149999900,89161600]⟩,⟨[Bfr89,Bfr1,Bfr37,Bfr2,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr10,Bfr17,Bfr105,Bfr119,Bfr120,Bfr121,Bfr122,Bfr85,Bfr67,Bfr128],[3,40120800,178321253,182516550,84694234,89161600,44874012,1957935,19648470,4500000,174,(-26895505),148125966,10465650,16144095,3855417,93353300,114860175,195021775]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr3,Bfr90,Bfr55,Bfr70,Bfr6,Bfr7,Bfr41,Bfr93,Bfr10,Bfr17,Bfr91,Bfr148,Bfr149,Bfr98,Bfr14,Bfr19],[4,53494400,21525460,375356944,152231600,35095780,287365212,48454180,59832016,2610580,26197960,33583660,6000000,6563826,114533552,122433760,(-156017420),17037735,13954200,5140556]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr21,Bfr37,Bfr3,Bfr90,Bfr55,Bfr70,Bfr6,Bfr7,Bfr41,Bfr93,Bfr10,Bfr17,Bfr91,Bfr148,Bfr149,Bfr150,Bfr115],[4,53494400,13954200,21525460,375356944,152231600,35095780,287365212,48454180,59832016,2610580,26197960,33583660,6000000,6415227,114533552,122433760,(-156017420),17037735,5140556]⟩,⟨[Bfr89,Bfr1,Bfr37,Bfr3,Bfr90,Bfr55,Bfr70,Bfr6,Bfr7,Bfr41,Bfr93,Bfr10,Bfr17,Bfr91,Bfr148,Bfr149,Bfr151,Bfr14,Bfr64,Bfr152],[4,53494400,375356944,152231600,35095780,287365212,48454180,59832016,2610580,26197960,33583660,6000000,40278820,114533552,122433760,(-156017420),17037735,13954200,21525460,5140556]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr37,Bfr3,Bfr55,Bfr6,Bfr7,Bfr8,Bfr10,Bfr17,Bfr91,Bfr148,Bfr149,Bfr161,Bfr15,Bfr110,Bfr162,Bfr67,Bfr59],[4,53494400,13954200,356643804,113293200,350689912,59832016,2610580,26197960,6000000,31132975,159145112,178323200,(-178323200),20755365,21525460,5140556,37176300,153146900,113291000]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr37,Bfr90,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr31,Bfr91,Bfr149,Bfr161,Bfr15,Bfr110,Bfr163,Bfr162,Bfr67,Bfr123],[9,120362400,31396950,2719392859,298059900,249582702,262984800,134622036,5873805,58945410,13500000,632086652,(-538232275),115511440,48432285,11566251,551732275,495899225,344580525,859109550]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr3,Bfr24,Bfr55,Bfr6,Bfr7,Bfr8,Bfr10,Bfr91,Bfr148,Bfr149,Bfr161,Bfr15,Bfr110,Bfr167,Bfr67,Bfr59,Bfr168],[44,588438400,153496200,1818029012,285901906,4143490938,658152176,28716380,288177560,66000000,360859122,2104506153,(-1266686645),18854138,236780060,56546116,1123748763,1684615900,1818004812,1123721414]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr37,Bfr2,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr10,Bfr91,Bfr148,Bfr149,Bfr161,Bfr15,Bfr110,Bfr169,Bfr67,Bfr170],[13,173856800,45351150,1769186213,184108600,771539314,184101450,194454052,8484385,85143370,19500000,362014914,303398225,(-501947050),56650030,69957745,16706807,57667000,497727425,198548825]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr37,Bfr90,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr10,Bfr119,Bfr161,Bfr15,Bfr110,Bfr167,Bfr169,Bfr67,Bfr123],[3,40120800,10465650,178321253,93353300,84694234,89161600,44874012,1957935,19648470,4500000,148125966,(-33260490),16144095,3855417,301168230,106146455,114860175,275869850]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr37,Bfr2,Bfr3,Bfr55,Bfr70,Bfr6,Bfr7,Bfr164,Bfr31,Bfr91,Bfr149,Bfr161,Bfr15,Bfr110,Bfr167,Bfr124,Bfr82],[14,187230400,48839700,1716719639,321011625,271994300,572150517,592998225,209412056,9137030,536014150,21000000,370210042,(-530732275),57077290,75339110,17991946,25547825,91692860,551732275]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr3,Bfr55,Bfr6,Bfr7,Bfr9,Bfr41,Bfr93,Bfr10,Bfr91,Bfr171,Bfr148,Bfr149,Bfr161,Bfr15,Bfr110,Bfr172,Bfr168],[52,695427200,181404600,15114341730,6992718282,777816208,33937540,5991485538,340573480,2433749426,78000000,1448059656,6340281852,3535076313,(-2007788200),226600120,279830980,66827228,1354409613,3961037539]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr37,Bfr3,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr10,Bfr91,Bfr148,Bfr149,Bfr161,Bfr15,Bfr110,Bfr175,Bfr176,Bfr67],[12,160483200,41862600,1090316962,113297600,825487736,113291000,179496048,7831740,78593880,18000000,242422661,365033100,(-365033100),33943345,64576380,15421668,28816225,66838275,459440700]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr37,Bfr2,Bfr3,Bfr55,Bfr70,Bfr6,Bfr7,Bfr164,Bfr31,Bfr91,Bfr149,Bfr161,Bfr15,Bfr110,Bfr175,Bfr124,Bfr82],[6,80241600,20931300,772233881,115678275,145766500,252506743,261441475,89748024,3915870,229720350,9000000,176909893,(-249354825),28111385,32288190,7710834,25547825,39296940,258354825]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr37,Bfr3,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr10,Bfr91,Bfr148,Bfr149,Bfr161,Bfr15,Bfr110,Bfr170,Bfr67,Bfr59],[13,173856800,45351150,1192516213,230668000,1002207314,68767450,194454052,8484385,85143370,19500000,362014914,476399225,(-501947050),56650030,69957745,16706807,25547825,497727425,161893400]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr37,Bfr90,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr31,Bfr91,Bfr149,Bfr161,Bfr15,Bfr110,Bfr170,Bfr177,Bfr67,Bfr123],[3,40120800,10465650,377505113,99353300,83194234,87661600,44874012,1957935,19648470,4500000,45395809,(-47170965),5443865,16144095,3855417,51670965,99179845,114860175,286369850]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr37,Bfr2,Bfr3,Bfr55,Bfr70,Bfr6,Bfr7,Bfr164,Bfr31,Bfr91,Bfr149,Bfr161,Bfr15,Bfr110,Bfr172,Bfr124,Bfr82],[39,521570400,136053450,4827911539,866874000,794195300,1602972092,1661047850,583362156,25453155,1493182275,58500000,1086044742,(-1505841150),169950090,209873235,50120421,25547825,255430110,1564341150]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr2,Bfr24,Bfr5,Bfr6,Bfr25,Bfr93,Bfr10,Bfr17,Bfr178,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr28,Bfr66],[108,1444348800,581187420,8608785538,1260702954,430477430,160825176,1615464432,31188720,1247332300,162000000,178703942,4603890050,12361533840,11640042256,(-2302315185),376763400,138795012,39296940,14952656900]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr2,Bfr5,Bfr6,Bfr41,Bfr10,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr188,Bfr189,Bfr190,Bfr191,Bfr66,Bfr45],[4,53494400,21525460,539223132,5956488,59832016,76573450,6000000,54483625,306468538,(-63393799),13954200,5140556,50375490,197902550,1305290,72261344,84210481,599999600,671794980]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr24,Bfr6,Bfr41,Bfr10,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr192,Bfr189,Bfr190,Bfr191,Bfr66,Bfr47,Bfr193],[12,160483200,64576380,448123560,179496048,229720350,18000000,275481765,1143467394,(-227525027),41862600,15421668,151126470,817769430,3915870,67409512,65913293,982229370,139174310,17869464]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr5,Bfr6,Bfr41,Bfr10,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr188,Bfr189,Bfr190,Bfr191,Bfr66,Bfr194],[4,53494400,21525460,671794980,545179620,59832016,76573450,6000000,54483625,306468538,(-63393799),13954200,5140556,50375490,197902550,1305290,72261344,84210481,599999600,539223132]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr2,Bfr5,Bfr6,Bfr8,Bfr10,Bfr149,Bfr195,Bfr119,Bfr179,Bfr14,Bfr19,Bfr189,Bfr175,Bfr85,Bfr196,Bfr67],[4,53494400,21525460,510023102,232928566,5956488,59832016,26197960,6000000,102563434,306294566,414860554,(-81459135),13954200,5140556,1305290,12232398,(-625178664),89510534,153146900]⟩]
private theorem Bfrk16:FQ.allOk 19 Bfrc16=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc17:List FQ.C:=[⟨[Bfr89,Bfr1,Bfr21,Bfr3,Bfr90,Bfr5,Bfr6,Bfr41,Bfr10,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr188,Bfr192,Bfr189,Bfr52,Bfr209],[12,160483200,64576380,9372084396,9537558992,17869464,179496048,229720350,18000000,5327021100,11246546064,(-2122039305),41862600,15421668,151126470,1775676296,1634524204,191682060,1264006998,375532380]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr24,Bfr5,Bfr6,Bfr41,Bfr10,Bfr178,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr192,Bfr189,Bfr52,Bfr66,Bfr210],[28,374460800,150678220,1003926224,41695416,418824112,536014150,42000000,278498060,1303482420,2875481616,(-570213945),97679400,35983892,352628430,1469533872,9137030,28542262,2730463328,88989708]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr24,Bfr5,Bfr6,Bfr41,Bfr10,Bfr178,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr211,Bfr66,Bfr212,Bfr213],[12,160483200,64576380,1900279572,712196736,17869464,179496048,229720350,18000000,594045312,1403590124,1023502864,(-205218705),41862600,15421668,151126470,7831740,1799998800,333650924,13873402]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr24,Bfr5,Bfr6,Bfr41,Bfr10,Bfr149,Bfr195,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr192,Bfr189,Bfr66,Bfr214],[4,53494400,21525460,23778640,143418032,5956488,59832016,76573450,6000000,106640900,65211068,410783088,(-81459135),13954200,5140556,50375490,237006032,1305290,102149296,4077466]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr2,Bfr5,Bfr6,Bfr8,Bfr31,Bfr149,Bfr195,Bfr119,Bfr179,Bfr14,Bfr19,Bfr189,Bfr215,Bfr85,Bfr196,Bfr67],[4,53494400,21525460,510023102,232928566,5956488,59832016,26197960,6000000,108679633,306294566,414860554,(-81459135),13954200,5140556,1305290,6116199,(-625178664),83510534,153146900]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr2,Bfr24,Bfr5,Bfr6,Bfr41,Bfr10,Bfr17,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr188,Bfr189,Bfr66,Bfr45],[4,53494400,21525460,539223132,208629100,5956488,59832016,76573450,6000000,4077466,106640900,410783088,(-81459135),13954200,5140556,50375490,302217100,1305290,599999600,800007804]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr5,Bfr6,Bfr41,Bfr10,Bfr17,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr192,Bfr189,Bfr177,Bfr66,Bfr47,Bfr216],[36,481449600,193729140,53608392,538488144,689161050,54000000,1065164414,2346780400,3744215812,(-912404755),125587800,46265004,453379410,2050031760,29674864,2726856580,3349964640,2346803764,35854508]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr2,Bfr5,Bfr6,Bfr41,Bfr10,Bfr17,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr192,Bfr177,Bfr66,Bfr47,Bfr217],[4,53494400,21525460,237398912,5956488,59832016,76573450,6000000,101865566,178323200,234677588,(-68406235),13954200,5140556,50375490,178323200,319470100,421676400,178325796,2610580]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr2,Bfr5,Bfr6,Bfr8,Bfr31,Bfr17,Bfr149,Bfr195,Bfr119,Bfr179,Bfr14,Bfr19,Bfr189,Bfr85,Bfr196,Bfr67],[4,53494400,21525460,497790704,237006032,5956488,59832016,26197960,6000000,4077466,106640900,302217100,410783088,(-81459135),13954200,5140556,1305290,(-608868800),87588000,153146900]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr2,Bfr24,Bfr5,Bfr6,Bfr41,Bfr10,Bfr91,Bfr149,Bfr179,Bfr14,Bfr19,Bfr44,Bfr66,Bfr228,Bfr229,Bfr217],[14,187230400,75339110,2463549482,2079158592,607648084,20847708,209412056,268007075,21000000,524041660,(-607648084),44235294,48839700,17991946,176314215,2099998600,1855910484,721282018,9137030]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr2,Bfr5,Bfr6,Bfr41,Bfr31,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr230,Bfr66,Bfr228,Bfr231,Bfr50],[4,53494400,21525460,449067004,591434732,5956488,59832016,76573450,6000000,(-7052900),183395488,54278865,13954200,5140556,50375490,1305290,626105400,442016700,100935300,582962934]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr2,Bfr5,Bfr6,Bfr41,Bfr31,Bfr178,Bfr234,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr230,Bfr66,Bfr235,Bfr236],[38,508196800,204491870,9521814764,1419471304,56586636,568404152,727447775,57000000,628373720,462807498,1213997348,(-319332130),132564900,48835282,478567155,12400255,5948001300,1818118610,2214544372]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr2,Bfr5,Bfr6,Bfr41,Bfr10,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr237,Bfr230,Bfr66,Bfr238,Bfr239,Bfr240],[12,160483200,64576380,2644236988,17869464,179496048,229720350,18000000,326038899,1244581662,(-244377405),41862600,15421668,151126470,434966396,3915870,2313282596,997201098,978852501,1344050100]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr2,Bfr5,Bfr6,Bfr41,Bfr31,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr237,Bfr66,Bfr238,Bfr241,Bfr192,Bfr242],[12,160483200,64576380,33963652,17869464,179496048,229720350,18000000,326038899,1244581662,(-244377405),41862600,15421668,151126470,108682229,1008145928,18348597,631654902,900535101,3915870]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr2,Bfr5,Bfr6,Bfr41,Bfr31,Bfr178,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr66,Bfr238,Bfr241,Bfr243],[8,106988800,43050920,761488043,204016963,11912976,119664032,153146900,12000000,326284167,869927600,829721108,(-162918270),27908400,10281112,100750980,1252210800,12232398,94819101,2610580]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr2,Bfr5,Bfr6,Bfr41,Bfr31,Bfr178,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr230,Bfr66,Bfr214,Bfr248],[4,53494400,21525460,301728104,149418032,5956488,59832016,76573450,6000000,147338900,384496150,377137988,(-81459135),13954200,5140556,50375490,1305290,626105400,37722566,50467650]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr2,Bfr5,Bfr6,Bfr41,Bfr10,Bfr178,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr230,Bfr66,Bfr210,Bfr252],[10,133736000,53813650,828249852,358545080,14891220,149580040,191433625,15000000,373347250,1009219284,1018802788,(-200589738),34885500,12851390,125938725,3263225,1565263500,65957818,12232398]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr90,Bfr5,Bfr6,Bfr41,Bfr31,Bfr17,Bfr171,Bfr178,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr262,Bfr263,Bfr264],[12,160483200,64576380,287018584,17869464,179496048,229720350,18000000,38338198,1122067984,748310500,1920966900,1441195664,(-283536105),41862600,15421668,151126470,381123300,390912232,7831740]⟩,⟨[Bfr89,Bfr1,Bfr21,Bfr37,Bfr5,Bfr6,Bfr41,Bfr31,Bfr17,Bfr171,Bfr178,Bfr149,Bfr119,Bfr179,Bfr14,Bfr19,Bfr44,Bfr262,Bfr263,Bfr264],[12,160483200,64576380,287018584,17869464,179496048,229720350,18000000,38338198,1409086568,748310500,1920966900,1441195664,(-283536105),41862600,15421668,151126470,381123300,390912232,7831740]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr21,Bfr37,Bfr2,Bfr5,Bfr6,Bfr25,Bfr41,Bfr30,Bfr93,Bfr31,Bfr17,Bfr178,Bfr149,Bfr195,Bfr119,Bfr265,Bfr19],[4,53494400,13954200,21525460,408789010,124509118,5956488,59832016,2610580,26197960,73014678,9245434,6000000,58529501,86391114,258538488,129434872,369013808,73627395,5140556]⟩,⟨[Bfr89,Bfr1,Bfr20,Bfr21,Bfr37,Bfr2,Bfr5,Bfr6,Bfr25,Bfr41,Bfr30,Bfr93,Bfr31,Bfr17,Bfr178,Bfr149,Bfr195,Bfr119,Bfr19,Bfr266],[4,53494400,13954200,21525460,408789010,124509118,5956488,59832016,2610580,26197960,73014678,9245434,6000000,132156896,86391114,258538488,129434872,369013808,5140556,73627395]⟩,⟨[Bfr89,Bfr20,Bfr21,Bfr37,Bfr55,Bfr70,Bfr6,Bfr7,Bfr41,Bfr93,Bfr10,Bfr31,Bfr17,Bfr178,Bfr148,Bfr149,Bfr195,Bfr267,Bfr138,Bfr27],[8,27908400,43050920,730037528,475254909,60081995,119664032,5221160,52395920,67167320,4457590,7542410,153505440,52000935,213542945,(-117165050),9583030,(-154320064),(-106988800),10281112]⟩,⟨[Bfr89,Bfr20,Bfr21,Bfr37,Bfr55,Bfr70,Bfr6,Bfr7,Bfr41,Bfr93,Bfr10,Bfr31,Bfr99,Bfr17,Bfr178,Bfr148,Bfr149,Bfr195,Bfr139,Bfr27],[8,27908400,43050920,730037528,475254909,60081995,119664032,5221160,52395920,67167320,4457590,7542410,106988800,200836704,52000935,213542945,(-117165050),9583030,(-154320064),10281112]⟩,⟨[Bfr89,Bfr20,Bfr21,Bfr37,Bfr55,Bfr70,Bfr6,Bfr7,Bfr41,Bfr93,Bfr10,Bfr31,Bfr17,Bfr178,Bfr148,Bfr149,Bfr195,Bfr268,Bfr140,Bfr27],[8,27908400,43050920,730037528,475254909,60081995,119664032,5221160,52395920,67167320,4457590,7542410,462145568,52000935,213542945,(-117165050),9583030,47331264,106988800,10281112]⟩,⟨[Bfr323,Bfr8,Bfr37,Bfr2,Bfr3,Bfr24,Bfr55,Bfr70,Bfr7,Bfr1,Bfr270,Bfr93,Bfr278,Bfr324,Bfr105,Bfr337,Bfr338,Bfr339,Bfr340,Bfr341],[60,327549120,224063160,438248856,80637652,197062064,163744728,224595228,157384440,14841660,208355940,169528900,106740927,251521128,141995736,21547920,671340,69428481,26230560,91647741]⟩,⟨[Bfr323,Bfr8,Bfr37,Bfr2,Bfr24,Bfr55,Bfr70,Bfr7,Bfr1,Bfr270,Bfr282,Bfr93,Bfr278,Bfr324,Bfr106,Bfr347,Bfr348,Bfr14,Bfr349,Bfr341],[20,109183040,74687720,146082952,92566572,30915620,51199120,52461480,4947220,29133154,40318826,29630416,37107162,83840376,23665956,30549247,7182640,223780,8743520,30549247]⟩,⟨[Bfr323,Bfr8,Bfr37,Bfr2,Bfr3,Bfr24,Bfr55,Bfr70,Bfr7,Bfr1,Bfr270,Bfr93,Bfr278,Bfr324,Bfr105,Bfr337,Bfr338,Bfr353,Bfr354,Bfr341],[60,327549120,224063160,438248856,80637652,197062064,163744728,224595228,157384440,14841660,208355940,169528900,203959005,251521128,141995736,21547920,671340,69428481,26230560,91647741]⟩,⟨[Bfr323,Bfr37,Bfr2,Bfr24,Bfr55,Bfr70,Bfr7,Bfr1,Bfr270,Bfr9,Bfr93,Bfr118,Bfr333,Bfr278,Bfr105,Bfr337,Bfr338,Bfr362,Bfr363,Bfr341],[3,5547371,19650128,5966884,7056079,10098604,7869222,742083,10417797,7134028,8969192,5655787,16377456,21565038,4837472,1077396,33567,22166568,1311528,3734019]⟩,⟨[Bfr447,Bfr8,Bfr37,Bfr2,Bfr3,Bfr24,Bfr55,Bfr70,Bfr7,Bfr1,Bfr270,Bfr93,Bfr278,Bfr324,Bfr105,Bfr315,Bfr337,Bfr339,Bfr340,Bfr341],[5,25442570,18587070,36887676,6592492,16428649,13351253,18651223,12311500,1235990,17632655,14206075,8942642,21117978,11983501,412855,2033660,5625021,2051900,7658681]⟩,⟨[Bfr447,Bfr8,Bfr37,Bfr2,Bfr3,Bfr24,Bfr55,Bfr70,Bfr7,Bfr1,Bfr270,Bfr93,Bfr278,Bfr324,Bfr105,Bfr347,Bfr348,Bfr14,Bfr349,Bfr341],[5,25442570,18587070,36887676,6592492,16428649,13351253,18651223,12311500,1235990,17632655,14206075,9867936,21117978,11983501,7658681,2033660,412855,2051900,7658681]⟩,⟨[Bfr447,Bfr8,Bfr37,Bfr2,Bfr3,Bfr24,Bfr55,Bfr70,Bfr7,Bfr1,Bfr270,Bfr93,Bfr278,Bfr324,Bfr105,Bfr353,Bfr348,Bfr448,Bfr354,Bfr341],[5,25442570,18587070,36887676,6592492,16428649,13351253,18651223,12311500,1235990,17632655,14206075,16985410,21117978,11983501,7658681,2033660,412855,2051900,7658681]⟩,⟨[Bfr447,Bfr37,Bfr2,Bfr24,Bfr55,Bfr70,Bfr7,Bfr1,Bfr270,Bfr9,Bfr93,Bfr118,Bfr333,Bfr278,Bfr105,Bfr337,Bfr338,Bfr362,Bfr363,Bfr341],[3,6718778,20359220,7605835,7124059,10304041,7386900,741594,10579593,3207292,8114921,4433464,15265542,23326620,5416715,1220196,247713,22616172,1231140,3930189]⟩]
private theorem Bfrk17:FQ.allOk 19 Bfrc17=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc18:List FQ.C:=[⟨[Bfr89,Bfr1,Bfr37,Bfr2,Bfr3,Bfr24,Bfr5,Bfr6,Bfr7,Bfr8,Bfr93,Bfr10,Bfr17,Bfr91,Bfr105,Bfr106,Bfr107,Bfr108,Bfr109,Bfr110,Bfr111],[12,160483200,1493372112,244144476,403803380,314905360,17869464,179496048,7831740,78593880,153146900,18000000,131167875,343600656,(-820874820),512663820,41862600,64576380,10574085,15421668,117013065]⟩,⟨[Bfr89,Bfr1,Bfr37,Bfr2,Bfr90,Bfr5,Bfr6,Bfr7,Bfr41,Bfr30,Bfr10,Bfr17,Bfr91,Bfr105,Bfr106,Bfr107,Bfr108,Bfr109,Bfr110,Bfr112],[6,80241600,746686056,1634948,35580130,8934732,89748024,3915870,39296940,151126470,9000000,241103535,483835168,(-410437410),178323200,20931300,32288190,141802285,7710834,195021775]⟩,⟨[Bfr89,Bfr1,Bfr37,Bfr2,Bfr3,Bfr24,Bfr5,Bfr6,Bfr7,Bfr8,Bfr93,Bfr10,Bfr17,Bfr91,Bfr105,Bfr106,Bfr108,Bfr113,Bfr114,Bfr115,Bfr111],[12,160483200,1493372112,244144476,403803380,314905360,17869464,179496048,7831740,78593880,153146900,18000000,193299726,343600656,(-820874820),512663820,64576380,52436685,41862600,15421668,117013065]⟩,⟨[Bfr89,Bfr1,Bfr37,Bfr2,Bfr90,Bfr5,Bfr6,Bfr7,Bfr41,Bfr30,Bfr10,Bfr17,Bfr91,Bfr105,Bfr106,Bfr113,Bfr114,Bfr15,Bfr115,Bfr112],[6,80241600,746686056,1634948,35580130,8934732,89748024,3915870,39296940,151126470,9000000,135654218,483835168,(-410437410),178323200,195021775,20931300,32288190,7710834,195021775]⟩,⟨[Bfr89,Bfr1,Bfr37,Bfr2,Bfr3,Bfr24,Bfr5,Bfr6,Bfr7,Bfr8,Bfr93,Bfr10,Bfr17,Bfr91,Bfr105,Bfr106,Bfr107,Bfr108,Bfr116,Bfr117,Bfr111],[12,160483200,1493372112,244144476,403803380,314905360,17869464,179496048,7831740,78593880,153146900,18000000,248814717,343600656,(-820874820),512663820,41862600,64576380,10574085,15421668,117013065]⟩,⟨[Bfr89,Bfr1,Bfr37,Bfr2,Bfr90,Bfr5,Bfr6,Bfr7,Bfr41,Bfr30,Bfr10,Bfr17,Bfr91,Bfr105,Bfr106,Bfr107,Bfr108,Bfr116,Bfr117,Bfr112],[6,80241600,746686056,1634948,35580130,8934732,89748024,3915870,39296940,151126470,9000000,26896471,483835168,(-410437410),178323200,20931300,32288190,141802285,7710834,195021775]⟩,⟨[Bfr89,Bfr37,Bfr2,Bfr3,Bfr24,Bfr5,Bfr6,Bfr7,Bfr8,Bfr93,Bfr10,Bfr99,Bfr17,Bfr105,Bfr106,Bfr64,Bfr107,Bfr108,Bfr129,Bfr130,Bfr111],[12,1493372112,244144476,403803380,314905360,17869464,179496048,7831740,78593880,153146900,18000000,160483200,635251731,(-820874820),512663820,20269251,41862600,44307129,504083856,15421668,117013065]⟩,⟨[Bfr89,Bfr37,Bfr2,Bfr90,Bfr5,Bfr6,Bfr7,Bfr41,Bfr30,Bfr10,Bfr99,Bfr17,Bfr105,Bfr106,Bfr107,Bfr108,Bfr129,Bfr130,Bfr112,Bfr131],[6,746686056,1634948,35580130,8934732,89748024,3915870,39296940,151126470,9000000,80241600,46896601,(-410437410),178323200,20931300,32288190,58554300,7710834,195021775,126380617]⟩,⟨[Bfr89,Bfr37,Bfr2,Bfr5,Bfr6,Bfr7,Bfr8,Bfr46,Bfr118,Bfr10,Bfr17,Bfr105,Bfr106,Bfr135,Bfr108,Bfr129,Bfr130,Bfr136,Bfr137,Bfr138],[3,224997903,63189009,4467366,44874012,1957935,19648470,33484950,114860175,4500000,10844442,(-205218705),89161600,46676650,16144095,29277150,3855417,10465650,23854929,(-40120800)]⟩,⟨[Bfr89,Bfr3,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr9,Bfr118,Bfr10,Bfr99,Bfr17,Bfr105,Bfr108,Bfr130,Bfr112,Bfr136,Bfr139,Bfr76,Bfr59],[1,270257048,103575115,105064237,14958004,652645,6549490,86160951,124447676,1500000,13373600,264,(-84308872),5381365,1285139,7951643,3488550,(-9759050),226031111,305543223]⟩,⟨[Bfr89,Bfr37,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr46,Bfr10,Bfr99,Bfr17,Bfr105,Bfr108,Bfr130,Bfr136,Bfr137,Bfr139,Bfr66,Bfr67,Bfr123],[3,178321253,84694234,89161600,44874012,1957935,19648470,195021775,4500000,40120800,792,(-26895505),16144095,3855417,10465650,23854929,(-29277150),93353300,114860175,182516550]⟩,⟨[Bfr89,Bfr37,Bfr5,Bfr6,Bfr7,Bfr80,Bfr31,Bfr99,Bfr17,Bfr105,Bfr108,Bfr130,Bfr136,Bfr137,Bfr139,Bfr66,Bfr76,Bfr81,Bfr124,Bfr82,Bfr125],[1,124447676,1489122,14958004,652645,113224603,1500000,13373600,264,20755365,5381365,1285139,3488550,7951643,(-9759050),149999900,24063003,74937878,6549490,1500000,35286725]⟩,⟨[Bfr89,Bfr37,Bfr2,Bfr5,Bfr6,Bfr7,Bfr8,Bfr41,Bfr118,Bfr10,Bfr99,Bfr17,Bfr105,Bfr108,Bfr130,Bfr136,Bfr137,Bfr139,Bfr66,Bfr77],[1,89160951,113224603,1489122,14958004,652645,5049490,1500000,35286725,1500000,13373600,264,20755365,5381365,1285139,3488550,7951643,(-9759050),149999900,89161600]⟩,⟨[Bfr89,Bfr37,Bfr2,Bfr55,Bfr70,Bfr6,Bfr7,Bfr8,Bfr10,Bfr99,Bfr17,Bfr105,Bfr108,Bfr130,Bfr136,Bfr137,Bfr139,Bfr85,Bfr67,Bfr128],[3,178321253,182516550,84694234,89161600,44874012,1957935,19648470,4500000,40120800,792,(-26895505),16144095,3855417,10465650,23854929,(-29277150),93353300,114860175,195021775]⟩,⟨[Bfr89,Bfr37,Bfr2,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr118,Bfr10,Bfr99,Bfr17,Bfr105,Bfr106,Bfr135,Bfr108,Bfr130,Bfr136,Bfr137,Bfr140],[3,224997903,29704059,4467366,44874012,1957935,19648470,33484950,148345125,4500000,10843650,58555092,(-205218705),89161600,46676650,16144095,3855417,10465650,23854929,29277150]⟩]
private theorem Bfrk18:FQ.allOk 20 Bfrc18=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem freshA64_0_64 {P:ℤ} (hp0:64≤P):Rules53 .a P ⟨150000450,148511328,-149999900,68406235,56042090,-124447726,-20755365,1500000,13373600,50,652645,3549490,-49375322,14958004,3488550,5381365,1285139⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un yn ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.pay.pos h.pay.pole.1 un yn hmin ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor yn hmin ezr erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ay rb hmin ez ezr z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un yn hmin ezr erz hz.hw z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ay hmin ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 un yn hmin ezr erz z0x0 z0x1 d0x2 d0x3
   ·rcases step53 p (219) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut ay hmin ez ezr erz z0x0 z0x1 d0x3 d1x0
    ·rcases splitMultiple53 h.hd (by decide) (4) with d2x0|d2x0
     ·rcases step53 e (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit ut yn hmin ezr erz z0x0 z0x1 d0x0 d0x3 d3x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz re ut ay hmin ez erz z0x0 z0x1 d0x0 d0x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz re ut ay erz z0x0 z0x1 d0x0 d1x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ay ezr erz z0x0 z0x1 d0x3 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ay hmin ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.pay.pole.1 un yn rb hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un yn rb hmin ezr erz z0x0 z0x1
  ·rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 0 h.q.hv.1 ez kwz d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 d2x0 d3x0 d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 14 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos yn hmin kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ay hmin ez az z0x0 z0x1 z0x2 d2x0 d4x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 16 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 yn hmin kwz z0x0 z0x1 z0x2 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ay hmin z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 18 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d4x0 d5x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 19 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hmin ez z0x0 z0x1 z0x2 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d2x0 d4x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ay hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ay hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ay hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d2x1 d3x0
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk ay hmin z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d2x2 d3x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk ay hmin z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d2x2 d4x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 27 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 yn hmin kz kwz z0x0 z0x1 z0x2 d1x0 d1x5 ve
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk yn hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk yn hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk yn hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av yn hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv yn hmin hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av yn hmin hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv yn hmin hg z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 5 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av yn cm hmin ef her z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv yn cm hmin ef gr hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av yn hmin hg hk hs lmu xmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv yn hmin hg hk hs lmu xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av yn hmin hg hk hs xmu wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv yn hmin hg hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av yn hmin hg hk hs lmu xmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv yn hmin hg hk hs lmu xmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 k (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 7 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue yn hmin hk g0x0 wax0 wax1 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 8 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re yn hmin hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 9 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pos uk ay hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d2x1 d2x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos re ut ue yn hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn hmin hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 6 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av yn cm hmin hk hs hX lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 7 ζ h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv yn cm hmin hk hs lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 hmin g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 8 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 re ue yn hmin hk hs rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (0) with d4x0|d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 9 ζ h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue yn cm hmin hk xmu y d0x0 d1x0 d2x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 10 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re yn cm hmin hk xmu y d1x0 d1x1 d2x0 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 11 ζ h.q.he.2 h.bi h.cz h.pay.pos uk ay cm hmin hk xmu y d1x0 d1x1 d2x0 d3x0 d4x0 d5x0 d5x1 d5x2 d5x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 12 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut ue yn cm hmin hk xmu y d1x0 d1x1 d2x0 d3x0 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 13 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn cm hmin hk xmu y d1x0 d1x1 d2x0 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk18 14 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue yn cm hmin hk hs rv xmu y d1x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut av yn hmin hg la high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut av yn hmin hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut av yn hmin hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitMultiple53 hkpe (by decide) (10) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk7 0 h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so hmin hg ie high.eq wax0 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 yn hmin hg la high.eq wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay hg high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hmin hg high.eq wax0 d1x0 d2x2
     ·rcases splitMultiple53 hwke (by decide) (65) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 i (0) with d4x0|d4x0
        ·rcases splitMultiple53 hkpe (by decide) (11) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 17 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 yn hg la high.eq wax0 wax1 wax2 d1x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn hg la high.eq wax0 wax1 wax2 d2x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ay hg high.eq wax0 wax1 wax2 d1x0 d3x1 d3x2
      ·rcases splitMultiple53 hkpe (by decide) (11) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 21 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos un ut av yn hg ie la high.eq wax0 wax1 wax2 d2x0 d3x0
       ·rcases splitMultiple53 hrp (by decide) (-12) with d4x0|d4x0
        ·rcases splitMultiple53 htri (by decide) (2) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk7 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d4x0 d5x0
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn hg la high.eq wax0 wax1 wax2 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ay hg high.eq wax0 wax1 wax2 d4x0 d6x1 d6x2
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 i (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn hg la high.eq wax0 wax1 wax2 d3x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay hg high.eq wax0 wax1 wax2 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ay hg high.eq wax0 wax1 wax2 d2x0 d5x1 d5x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.floor av yn hmin lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d0x0 d1x4
    ·rcases splitMultiple53 hrp (by decide) (-12) with d1x0|d1x0
     ·rcases splitMultiple53 hkpe (by decide) (14) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 wax0 d0x1 d1x0 d2x0
      ·rcases splitMultiple53 hgap (by decide) (12) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 e (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 28 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut yn high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d2x0 d3x0 d4x0 d5x0
         ·rcases step53 b (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 29 ζ h.q.hc h.q.hX h.q.ha h.cz ut yn high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 30 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut yn high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d2x0 d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 31 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x0 d4x0 d4x1 d4x5
       ·rcases splitMultiple53 hwke (by decide) (79) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 0 h.q.he.2 h.q.ha high.eq g0x0 wax0 d0x1 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 0 g0x0 wax0 d1x0 d4x0 d5x0
         ·rcases step53 p (213) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 0 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut yn high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d5x0 d6x0
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·rcases splitMultiple53 hgre (by decide) (1) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 1 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut yn lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d5x0 d7x0 d8x0
            ·rcases splitMultiple53 h.hd (by decide) (5) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut yn lm high.eq g0x0 wax0 wax1 wax2 d0x0 d6x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut yn high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ay high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d3x0 d7x0 d7x1 d7x5
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 5 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut yn hmin high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d2x0 d3x0
       ·rcases step53 p (194) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 6 ζ h.q.hc h.q.hX h.bi h.cz ut yn hmin high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 7 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut yn hmin high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ay hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
      ·rcases step53 k (53) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 3 h.q.he.2 hmin lm high.eq g0x0 wax0 d0x1 d1x0 d3x0
       ·rcases splitMultiple53 hwke (by decide) (69) with d4x0|d4x0
        ·rcases step53 p (194) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk7 3 h.q.he.2 hmin hg high.eq wax0 d0x2 d0x3 d1x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut yn hg high.eq wax0 wax1 wax2 d0x0 d1x0 d3x0 d4x0 d5x0
        ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut ay high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0 d5x0
         ·rcases splitMultiple53 hkpe (by decide) (17) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 4 h.q.hi h.q.ha lm high.eq g0x0 wax0 d0x1 d1x0 d5x0 d6x0
          ·rcases splitGap53 h.q.hp (by decide) (27) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut ay lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d6x0 d7x0
           ·rcases splitMultiple53 hgap (by decide) (14) with d8x0|d8x0
            ·rcases h.highCash64 high with ⟨d9x0,d9x1⟩|d9x0|⟨d9x0,d9x1,d9x2,d9x3⟩|⟨d9x0,d9x1,d9x2,d9x3⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 12 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut yn high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 13 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut ay high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d7x0 d9x1 d9x2 d9x3
             ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut ay lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d7x0 d9x1 d9x3
            ·rcases splitMultiple53 h.hd (by decide) (5) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 1 high.eq g0x0 d7x0 d8x0 d9x0
             ·rcases splitMultiple53 hgap (by decide) (16) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut ay lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d9x0 d10x0
              ·rcases splitMultiple53 hkpe (by decide) (21) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 5 h.q.ha lm high.eq g0x0 wax0 d0x1 d1x0 d2x0 d10x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 16 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut yn lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d11x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 1 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 17 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz ut ay hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 18 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut ay hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.floor ut uv av ay hmin lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.floor ut uv av ay hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 21 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos ut av yn ay hmin lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 22 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos ut av yn ay cm hmin lm la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 23 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos ut av yn ay hmin lm la high.eq high.w2 g0x0 g0x1 y
theorem freshA64_1_64 {P:ℤ} (hp0:64≤P):Rules53 .a P ⟨18533909,17519734,-16454536,5119912,8476445,-13595756,0,0,5459152,9861370,247361,3472599,-8027680,2623074,359132,11189,437176⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 0 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue hmin ezr erz kz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor re av hmin ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb hmin ez ezr z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit re ut hmin erz z0x0 z0x1 d0x0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un hmin ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 re ut ue hmin erz z0x0 z0x1 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut hmin erz hz.hw z0x0 z0x1 d0x0 d0x3 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x0 d1x0
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases step53 p (219) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 7 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut hmin ez z0x0 z0x1 d0x0 d0x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut hmin z0x0 z0x1 d0x0 d0x3 d1x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 6 h.q.he.1 h.q.hv.2 hmin z0x0 d0x3 d2x0 d3x0 d4x0 d4x1 vr
      ·rcases splitMultiple53 h.hd (by decide) (4) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d0x3 d2x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ue hmin ezr z0x0 z0x1 d0x3 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un hmin ez ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi ut rb hmin ez ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut rb hmin ez ezr erz z0x0 z0x1
  ·rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 0 h.q.hv.1 ez kwz d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos hmin z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 4 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 hmin kwz z0x0 z0x1 z0x2 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 30 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ay hmin z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hmin ez z0x0 z0x1 z0x2 d2x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk hmin z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d2x2 d3x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d1x5 ve d2x0 d2x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut uk hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hmin hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 20 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hmin ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 1 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm hmin ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 24 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk lmu xmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hmin hg hk lmu xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 25 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hmin hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hmin hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk lmu xmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hmin hg hk lmu xmu wax0 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk10 21 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re ut ur hmin hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk17 27 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hmin hk lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hmin hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 hmin g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 6 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hmin hk rv xmu g0x0 y d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 7 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hmin hk rv xmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 8 ζ h.q.hi h.b0 h.so h.cz h.pay.pos re ut ue cm hmin hk rv xmu y d0x0 d1x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 9 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 11 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 13 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av hmin ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hkpe (by decide) (13) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 2 h.q.he.1 h.q.ha hmin high.eq g0x0 wax0 d0x1 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (22) with d3x0|d3x0
       ·rcases splitMultiple53 hgre (by decide) (0) with d4x0|d4x0
        ·rcases splitMultiple53 hwke (by decide) (71) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 14 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 3 hg high.eq wax0 d3x0 d4x0 d5x0
        ·rcases splitMultiple53 hwke (by decide) (70) with d5x0|d5x0
         ·rcases splitMultiple53 h.hd (by decide) (4) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm wax0 d5x0 d6x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk2 0 h.q.ha d0x1 d4x0 d6x0
          ·rcases splitMultiple53 hgap (by decide) (11) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 4 hg high.eq wax0 d4x0 d5x0 d7x0
           ·rcases splitMultiple53 hkpe (by decide) (14) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 5 h.q.he.2 h.q.ha high.eq g0x0 wax0 d0x1 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 6 h.q.he.2 hg high.eq wax0 d3x0 d7x0 d8x0
       ·rcases splitMultiple53 hgap (by decide) (11) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 16 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 3 high.eq g0x0 d3x0 d4x0 d5x0
         ·rcases splitMultiple53 hkpe (by decide) (16) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 7 h.q.he.1 h.q.ha high.eq g0x0 wax0 d0x1 d5x0 d6x0
          ·rcases splitMultiple53 hgap (by decide) (13) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 17 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d5x0 d7x0
           ·rcases splitMultiple53 hkpe (by decide) (17) with d8x0|d8x0
            ·rcases step53 p (213) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk7 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d5x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 18 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d7x0 d8x0 d9x0
            ·rcases splitMultiple53 hrp (by decide) (-15) with d9x0|d9x0
             ·rcases splitMultiple53 hwke (by decide) (97) with d10x0|d10x0
              ·rcases splitMultiple53 h4 (by decide) (33) with d11x0|d11x0
               ·rcases step53 e (0) with d12x0|d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 8 h.q.ha high.eq g0x0 wax0 d0x1 d9x0 d11x0 d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 19 ζ h.q.hc h.q.hX h.q.hv.2 h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d9x0 d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 8 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm wax0 d10x0 d11x0
              ·rcases splitMultiple53 h.hd (by decide) (5) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 4 g0x0 wax0 d9x0 d10x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 20 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 21 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d8x0 d9x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
      ·rcases step53 k (53) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 3 h.q.he.2 hmin lm high.eq g0x0 wax0 d0x1 d1x0 d3x0
       ·rcases splitMultiple53 hwke (by decide) (69) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 24 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0 d5x0
         ·rcases splitMultiple53 hkpe (by decide) (17) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 4 h.q.hi h.q.ha lm high.eq g0x0 wax0 d0x1 d1x0 d5x0 d6x0
          ·rcases splitGap53 h.q.hp (by decide) (27) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d6x0 d7x0
           ·rcases splitMultiple53 hgap (by decide) (14) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d7x0 d8x0
            ·rcases splitMultiple53 h.hd (by decide) (5) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 1 high.eq g0x0 d7x0 d8x0 d9x0
             ·rcases splitMultiple53 hgap (by decide) (16) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d10x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 1 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 29 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 29 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av hmin lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm hmin lm la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsFreshA6464
