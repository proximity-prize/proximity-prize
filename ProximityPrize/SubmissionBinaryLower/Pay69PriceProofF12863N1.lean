import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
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
private noncomputable def fg73r2:FQ.R:=.le (.mul (2) (.k 512)) (.v 0)
private noncomputable def fg73r3:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def fg73r4:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def fg73r5:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def fg73r6:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fg73r7:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fg73r8:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def fg73r9:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r10:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def fg73r11:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fg73r12:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def fg73r13:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def fg73r14:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r15:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def fg73r16:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 3))
private noncomputable def fg73r17:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r18:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r19:FQ.R:=.le (.k 512) (.v 0)
private noncomputable def fg73r20:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def fg73r21:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (5) (.k 512))
private noncomputable def fg73r22:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def fg73r23:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 4)
private noncomputable def fg73r24:FQ.R:=.le (.v 3) (.k 360)
private noncomputable def fg73r25:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def fg73r26:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def fg73r27:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 512))
private noncomputable def fg73r28:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def fg73r29:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r30:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def fg73r31:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r32:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def fg73r33:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def fg73r34:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def fg73r35:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def fg73r36:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r37:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def fg73r38:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r39:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r40:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def fg73r41:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def fg73r42:FQ.R:=.le (.k 512) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def fg73r43:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def fg73r44:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r45:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r46:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r47:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def fg73r48:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def fg73r49:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fg73r50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 512))
private noncomputable def fg73r51:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def fg73r52:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (3) (.k 512))
private noncomputable def fg73r53:FQ.R:=.le (.v 7) (.k 460)
private noncomputable def fg73r54:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def fg73r55:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fg73r56:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def fg73r57:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def fg73r58:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r59:FQ.R:=.le (.k 512) (.v 5)
private noncomputable def fg73r60:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def fg73r61:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def fg73r62:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (3) (.k 512))
private noncomputable def fg73r63:FQ.R:=.le (.mul (2) (.add (.k 230) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def fg73r64:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def fg73r65:FQ.R:=.le (.v 8) (.k 462)
private noncomputable def fg73r66:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r67:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r68:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def fg73r69:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def fg73r70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 512))
private noncomputable def fg73r71:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 178))
private noncomputable def fg73r72:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r73:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def fg73r74:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def fg73r75:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 512))
private noncomputable def fg73r76:FQ.R:=.le (.v 8) (.k 358)
private noncomputable def fg73r77:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def fg73r78:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 512))
private noncomputable def fg73r79:FQ.R:=.le (.v 3) (.k 333)
private noncomputable def fg73r80:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fg73r81:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fg73r82:FQ.R:=.eq (.v 4) (.k 512)
private noncomputable def fg73r83:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 512))
private noncomputable def fg73r84:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (4) (.v 8))) (.mul (10) (.v 2))) (.mul (48) (.v 1))) (.k 28)) (.v 9)
private noncomputable def fg73r85:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 6) (.v 0))
private noncomputable def fg73r86:FQ.R:=.le (.sub (.v 8) (.mul (2) (.v 2))) (.mul (4) (.k 170))
private noncomputable def fg73r87:FQ.R:=.le (.v 9) (.k 658)
private noncomputable def fg73r88:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r89:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (319518695) (.sub (.v 0) (.v 1))) (.mul (263774152) (.v 1))) (.mul (-361793545) (.v 2))) (.mul (71718665) (.v 3))) (.mul (225238262) (.sub (.v 4) (.v 5)))) (.mul (-296940927) (.v 6))) (.mul (-11998662) (.sub (.v 7) (.v 5)))) (.mul (71959204) (.v 8))) (.mul (6019011) (.v 9))) (.mul (9007522) (.v 10))) (.mul (70076254) (.v 11))) (.mul (11522438) (.v 12))) (.mul (3997734) (.v 13))) (.k 0)
private noncomputable def fg73r90:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r91:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r92:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r93:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r94:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r95:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r96:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r97:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r98:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r99:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r100:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r101:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r102:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r103:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def fg73r104:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def fg73r105:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r106:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r107:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r108:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r109:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def fg73r110:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fg73r111:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r112:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fg73r113:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 14)
private noncomputable def fg73r114:FQ.R:=.le (.k 512) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r115:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fg73r116:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r117:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r118:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r119:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r120:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r121:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def fg73r122:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r123:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fg73r124:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r125:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def fg73r126:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r127:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r128:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r129:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def fg73r130:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r131:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r132:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r133:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r134:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r135:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r136:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r137:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r138:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r139:FQ.R:=.le (.v 14) (.mul (2) (.v 4))
private noncomputable def fg73r140:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def fg73r141:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r142:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r143:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r144:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (319518695) (.sub (.v 0) (.v 1))) (.mul (263774152) (.v 1))) (.mul (-361793545) (.v 2))) (.mul (71718665) (.v 3))) (.mul (225238262) (.sub (.v 4) (.v 5)))) (.mul (-296940927) (.v 6))) (.mul (-11998662) (.sub (.v 7) (.v 5)))) (.mul (71959204) (.v 8))) (.mul (593886855) (.v 6))) (.mul (6019011) (.v 9))) (.mul (9007522) (.v 10))) (.mul (-166015759) (.v 11))) (.mul (70076254) (.v 12))) (.mul (11522438) (.v 13))) (.mul (3997734) (.v 14))) (.k 0)
private noncomputable def fg73r145:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def fg73r146:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r147:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def fg73r148:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def fg73r149:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r150:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 512))) (.v 14)
private noncomputable def fg73r151:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def fg73r152:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fg73r153:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r154:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fg73r155:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r156:FQ.R:=.le (.mul (-15) (.k 512)) (.v 14)
private noncomputable def fg73r157:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r158:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r159:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def fg73r160:FQ.R:=.le (.mul (4) (.k 512)) (.v 13)
private noncomputable def fg73r161:FQ.R:=.le (.mul (30) (.k 512)) (.v 14)
private noncomputable def fg73r162:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def fg73r163:FQ.R:=.le (.mul (-13) (.k 512)) (.v 14)
private noncomputable def fg73r164:FQ.R:=.le (.mul (2) (.add (.k 230) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r165:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r166:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fg73r167:FQ.R:=.le (.add (.k 462) (.k 1)) (.v 4)
private noncomputable def fg73r168:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def fg73r169:FQ.R:=.le (.mul (-3) (.k 512)) (.v 14)
private noncomputable def fg73r170:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r171:FQ.R:=.le (.v 7) (.k 666)
private noncomputable def fg73r172:FQ.R:=.le (.add (.k 666) (.k 1)) (.v 7)
private noncomputable def fg73r173:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (150812399) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-113902045) (.v 2))) (.mul (22433125) (.v 3))) (.mul (69771079) (.sub (.v 4) (.v 5)))) (.mul (-92188204) (.v 6))) (.mul (-7712379) (.sub (.v 7) (.v 5)))) (.mul (16460954) (.v 8))) (.mul (2294062) (.v 9))) (.mul (5752358) (.v 10))) (.mul (30175061) (.v 11))) (.mul (3267607) (.v 12))) (.mul (1784321) (.v 13))) (.mul (964047) (.v 14))) (.k 0)
private noncomputable def fg73r174:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r175:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r176:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def fg73r177:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fg73r178:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fg73r179:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fg73r180:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fg73r181:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def fg73r182:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def fg73r183:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r184:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.neg (.k 2)))
private noncomputable def fg73r185:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r186:FQ.R:=.le (.mul (128) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r187:FQ.R:=.le (.v 4) (.k 32)
private noncomputable def fg73r188:FQ.R:=.le (.add (.k 32) (.k 1)) (.v 4)
private noncomputable def fg73r189:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fg73r190:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r191:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fg73r192:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 10)
private noncomputable def fg73r193:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r194:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fg73r195:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fg73r196:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def fg73r197:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r198:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r199:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fg73r200:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r201:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def fg73r202:FQ.R:=.le (.add (.v 15) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def fg73r203:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def fg73r204:FQ.R:=.le (.v 15) (.k 512)
private noncomputable def fg73r205:FQ.R:=.le (.mul (-10) (.k 512)) (.v 14)
private noncomputable def fg73r206:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fg73r207:FQ.R:=.le (.v 15) (.mul (2) (.k 512))
private noncomputable def fg73r208:FQ.R:=.le (.mul (2) (.k 512)) (.v 13)
private noncomputable def fg73r209:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def fg73r210:FQ.R:=.le (.v 15) (.mul (3) (.k 512))
private noncomputable def fg73r211:FQ.R:=.le (.mul (6) (.k 512)) (.v 14)
private noncomputable def fg73r212:FQ.R:=.le (.sub (.v 15) (.k 512)) (.v 13)
private noncomputable def fg73r213:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def fg73r214:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (5) (.v 15))) (.v 14)
private noncomputable def fg73r215:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def fg73r216:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def fg73r217:FQ.R:=.le (.mul (4) (.v 11)) (.v 15)
private noncomputable def fg73r218:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fg73r219:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def fg73r220:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def fg73r221:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def fg73r222:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r223:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def fg73r224:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def fg73r225:FQ.R:=.le (.mul (0) (.k 512)) (.v 14)
private noncomputable def fg73r226:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fg73r227:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 230))
private noncomputable def fg73r228:FQ.R:=.le (.add (.k 460) (.k 1)) (.v 4)
private noncomputable def fg73r229:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def fg73r230:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def fg73r231:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 179))
private noncomputable def fg73r232:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fg73r233:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fg73r234:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 3)
private noncomputable def fg73r235:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r236:FQ.R:=.le (.add (.k 360) (.k 1)) (.v 4)
private noncomputable def fg73r237:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fg73r238:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fg73r239:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r240:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def fg73r241:FQ.R:=.le (.mul (-12) (.k 512)) (.v 14)
private noncomputable def fg73r242:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 170))
private noncomputable def fg73r243:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 170))
private noncomputable def fg73r244:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 15)
private noncomputable def fg73r245:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r246:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r247:FQ.R:=.le (.v 3) (.k 426)
private noncomputable def fg73r248:FQ.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def fg73r249:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 171))
private noncomputable def fg73r250:FQ.R:=.le (.mul (2) (.add (.k 171) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r251:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def fg73r252:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fg73r253:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r254:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r255:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fg73r256:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r257:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r258:FQ.R:=.le (.mul (-9) (.k 512)) (.v 14)
private noncomputable def fg73r259:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r260:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def fg73r261:FQ.R:=.le (.mul (-6) (.k 512)) (.v 14)
private noncomputable def fg73r262:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def fg73r263:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r264:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def fg73r265:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r266:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r267:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r268:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def fg73r269:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r270:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r271:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def fg73r272:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r273:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fg73r274:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r275:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def fg73r276:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r277:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r278:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r279:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r280:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r281:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r282:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r283:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def fg73r284:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r285:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r286:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r287:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r288:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def fg73r289:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def fg73r290:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 3))
private noncomputable def fg73r291:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (150812399) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-113902045) (.v 2))) (.mul (22433125) (.v 3))) (.mul (69771079) (.sub (.v 4) (.v 5)))) (.mul (-92188204) (.v 6))) (.mul (-7712379) (.sub (.v 7) (.v 5)))) (.mul (16460954) (.v 8))) (.mul (244014011) (.v 6))) (.mul (2294062) (.v 9))) (.mul (5752358) (.v 10))) (.mul (-47338985) (.v 11))) (.mul (30175061) (.v 12))) (.mul (3267607) (.v 13))) (.mul (1784321) (.v 14))) (.mul (964047) (.v 15))) (.k 0)
private noncomputable def fg73r292:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def fg73r293:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def fg73r294:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def fg73r295:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def fg73r296:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 15)
private noncomputable def fg73r297:FQ.R:=.le (.mul (-15) (.k 128)) (.v 15)
private noncomputable def fg73r298:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r299:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r300:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def fg73r301:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def fg73r302:FQ.R:=.le (.mul (3) (.k 128)) (.v 14)
private noncomputable def fg73r303:FQ.R:=.le (.mul (30) (.k 128)) (.v 15)
private noncomputable def fg73r304:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def fg73r305:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r306:FQ.R:=.le (.v 16) (.mul (2) (.k 512))
private noncomputable def fg73r307:FQ.R:=.le (.v 16) (.mul (3) (.k 512))
private noncomputable def fg73r308:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def fg73r309:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def fg73r310:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (5) (.v 16))) (.v 14)
private noncomputable def fg73r311:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fg73r312:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def fg73r313:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r314:FQ.R:=.le (.neg (.k 128)) (.v 14)
private noncomputable def fg73r315:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def fg73r316:FQ.R:=.le (.mul (-10) (.k 128)) (.v 15)
private noncomputable def fg73r317:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r318:FQ.R:=.le (.v 16) (.mul (2) (.k 128))
private noncomputable def fg73r319:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def fg73r320:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def fg73r321:FQ.R:=.le (.v 16) (.mul (3) (.k 128))
private noncomputable def fg73r322:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def fg73r323:FQ.R:=.le (.mul (6) (.k 128)) (.v 15)
private noncomputable def fg73r324:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def fg73r325:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 128))) (.v 14)
private noncomputable def fg73r326:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def fg73r327:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def fg73r328:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def fg73r329:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def fg73r330:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def fg73r331:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def fg73r332:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fg73r333:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def fg73r334:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def fg73r335:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def fg73r336:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def fg73r337:FQ.R:=.le (.mul (-13) (.k 128)) (.v 15)
private noncomputable def fg73r338:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 57))
private noncomputable def fg73r339:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r340:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r341:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def fg73r342:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def fg73r343:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fg73r344:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fg73r345:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fg73r346:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fg73r347:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def fg73r348:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def fg73r349:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r350:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def fg73r351:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def fg73r352:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fg73r353:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r354:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r355:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fg73r356:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r357:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r358:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def fg73r359:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r360:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def fg73r361:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def fg73r362:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def fg73r363:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fg73r364:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r365:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def fg73r366:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def fg73r367:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def fg73r368:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 14)
private noncomputable def fg73r369:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩,⟨[fg73r4,fg73r5],[1,1]⟩]
private theorem fg73k0:FQ.allOk 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r6,fg73r7,fg73r8],[1,1,1]⟩,⟨[fg73r0,fg73r9,fg73r10],[1,2,1]⟩,⟨[fg73r11,fg73r12,fg73r13],[2,1,1]⟩,⟨[fg73r14,fg73r15,fg73r16],[2,1,1]⟩]
private theorem fg73k1:FQ.allOk 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r17,fg73r18],[1,1]⟩]
private theorem fg73k2:FQ.allOk 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r19,fg73r20,fg73r21,fg73r22,fg73r23,fg73r24],[8,-4,1,4,4,8]⟩]
private theorem fg73k3:FQ.allOk 5 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r14,fg73r25,fg73r26,fg73r27,fg73r28,fg73r29,fg73r30],[10,12,-6,1,10,-6,2]⟩,⟨[fg73r31,fg73r32,fg73r33,fg73r34,fg73r35],[4,4,4,1,4]⟩]
private theorem fg73k4:FQ.allOk 6 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r31,fg73r36,fg73r37,fg73r38,fg73r39,fg73r40,fg73r41,fg73r42,fg73r43],[1,51,43,2,2,1,4,1,1]⟩,⟨[fg73r31,fg73r44,fg73r45,fg73r38,fg73r46,fg73r47,fg73r48,fg73r49,fg73r50],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r31,fg73r44,fg73r45,fg73r38,fg73r46,fg73r47,fg73r48,fg73r49,fg73r51],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r31,fg73r44,fg73r45,fg73r38,fg73r46,fg73r47,fg73r49,fg73r52,fg73r53],[14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r31,fg73r36,fg73r37,fg73r38,fg73r39,fg73r40,fg73r41,fg73r54,fg73r43],[1,51,43,2,2,1,4,1,1]⟩,⟨[fg73r31,fg73r44,fg73r45,fg73r38,fg73r46,fg73r55,fg73r48,fg73r49,fg73r56],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r31,fg73r44,fg73r45,fg73r38,fg73r46,fg73r55,fg73r48,fg73r49,fg73r57],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem fg73k5:FQ.allOk 8 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r31,fg73r36,fg73r58,fg73r59,fg73r60,fg73r61,fg73r62,fg73r63,fg73r64,fg73r65],[14,2,2,12,6,-6,1,6,6,16]⟩,⟨[fg73r14,fg73r36,fg73r37,fg73r38,fg73r66,fg73r67,fg73r68,fg73r69,fg73r70,fg73r71],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r31,fg73r36,fg73r45,fg73r72,fg73r47,fg73r73,fg73r74,fg73r75,fg73r76,fg73r77],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[fg73r31,fg73r36,fg73r58,fg73r59,fg73r60,fg73r61,fg73r78,fg73r64,fg73r79,fg73r80],[56,8,8,8,24,-4,-1,4,20,24]⟩]
private theorem fg73k6:FQ.allOk 9 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r31,fg73r36,fg73r45,fg73r81,fg73r82,fg73r83,fg73r84,fg73r85,fg73r86,fg73r87,fg73r88],[105,48,2,60,120,-10,1,100,4,1,55]⟩]
private theorem fg73k7:FQ.allOk 10 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r89,fg73r90,fg73r31,fg73r91,fg73r92,fg73r93,fg73r94,fg73r95,fg73r96,fg73r97,fg73r98,fg73r99,fg73r100,fg73r101,fg73r102],[2,143918408,127993341,111489086,140152508,12038022,18015044,194358891,232120309,194358891,167402654,32000,-143405330,23044876,7995468]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r31,fg73r91,fg73r92,fg73r93,fg73r88,fg73r104,fg73r105,fg73r106,fg73r107,fg73r108,fg73r109,fg73r110],[2,143918408,23044876,527516304,111489086,140152508,12038022,93309222,18015044,129705236,167434654,593881854,426479200,24668983,7995468]⟩]
private theorem fg73k8:FQ.allOk 14 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r89,fg73r90,fg73r103,fg73r111,fg73r45,fg73r66,fg73r91,fg73r92,fg73r112,fg73r107,fg73r97,fg73r98,fg73r113,fg73r114,fg73r115,fg73r116],[4,287836816,46089752,225524052,1223379666,351304546,222978172,280305016,15068522,35809410,381441590,935930628,60106132,48012505,15990936,9007522]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r66,fg73r91,fg73r92,fg73r107,fg73r97,fg73r98,fg73r113,fg73r117,fg73r114,fg73r115,fg73r118,fg73r116],[12,863510448,138269256,1895076070,692269110,668934516,840915048,469072758,1144324770,1739438156,361140660,1068353728,204311603,47972808,15068522,27022566]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r119,fg73r45,fg73r91,fg73r92,fg73r120,fg73r94,fg73r95,fg73r107,fg73r97,fg73r114,fg73r115,fg73r118,fg73r121],[1,71959204,11522438,37042071,41123116,55744543,70076254,174002492,9007522,92859380,96817681,153049490,53037817,3997734,2006337,204097547]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r66,fg73r91,fg73r92,fg73r122,fg73r104,fg73r107,fg73r98,fg73r114,fg73r115,fg73r123,fg73r124,fg73r125],[4,287836816,46089752,452496700,567905054,222978172,280305016,44292906,426479200,26130064,1057150628,48180461,15990936,390449112,12038022,120380220]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r111,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r120,fg73r104,fg73r98,fg73r114,fg73r115,fg73r123,fg73r127],[4,287836816,46089752,471288020,572876920,146510284,371437520,222978172,280305016,120380220,426479200,1057150628,48180461,15990936,390449112,12038022]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r126,fg73r91,fg73r92,fg73r120,fg73r94,fg73r95,fg73r97,fg73r98,fg73r117,fg73r114,fg73r115,fg73r128],[4,287836816,46089752,352582200,146510284,222978172,280305016,120380220,36030088,371437520,612197960,214425088,361204660,48180461,15990936,12038022]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r111,fg73r126,fg73r91,fg73r92,fg73r94,fg73r95,fg73r97,fg73r98,fg73r117,fg73r114,fg73r115,fg73r129,fg73r130],[4,287836816,46089752,64469340,146510284,222978172,280305016,36030088,10296860,431627630,218704318,477305650,48180461,15990936,180570330,12038022]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r126,fg73r91,fg73r92,fg73r120,fg73r94,fg73r95,fg73r97,fg73r98,fg73r117,fg73r114,fg73r115,fg73r131],[4,287836816,46089752,272328720,146510284,222978172,280305016,80253480,36030088,371437520,612197960,174298348,401331400,48180461,15990936,2006337]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r126,fg73r91,fg73r92,fg73r120,fg73r94,fg73r95,fg73r97,fg73r98,fg73r117,fg73r114,fg73r115,fg73r132],[8,575673632,92179504,544657440,293020568,445956344,560610032,80253480,72060176,742875040,1224395920,348596696,963169760,96360922,31981872,2006337]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r111,fg73r66,fg73r91,fg73r92,fg73r104,fg73r98,fg73r117,fg73r114,fg73r115,fg73r123,fg73r133,fg73r134,fg73r125],[20,1439184080,230448760,1110879320,3322290440,1114890860,1401525080,2132396000,4187173970,837278530,240902305,79954680,1952245560,3266258,56923852,667226260]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r111,fg73r126,fg73r66,fg73r91,fg73r92,fg73r120,fg73r104,fg73r98,fg73r117,fg73r114,fg73r115,fg73r123,fg73r127],[4,287836816,46089752,184849560,146510284,371437520,222978172,280305016,120380220,426479200,770712168,286438460,48180461,15990936,390449112,12038022]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r66,fg73r91,fg73r92,fg73r104,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r133,fg73r80,fg73r135,fg73r125],[20,1439184080,230448760,3590330450,1114890860,1401525080,1261958970,870437030,2747498420,240902305,79954680,1081808530,3266258,596836240,56923852,667226260]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r126,fg73r66,fg73r91,fg73r92,fg73r120,fg73r104,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r80,fg73r128],[4,287836816,46089752,146510284,537495760,222978172,280305016,120380220,351777000,74702200,575629748,48180461,15990936,315746912,176291100,12038022]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r126,fg73r66,fg73r91,fg73r92,fg73r104,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r133,fg73r80,fg73r136],[4,287836816,46089752,26130064,597685870,222978172,280305016,291586890,134892310,575629748,48180461,15990936,255556802,6019011,146196045,6019011]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r66,fg73r91,fg73r92,fg73r104,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r133,fg73r80,fg73r137,fg73r125],[260,18709393040,2995833880,43258864730,14493581180,18219826040,14128512530,13592635470,33440525380,3131729965,1039410840,11786556810,99385206,6905013340,113847704,7535464340]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r126,fg73r66,fg73r91,fg73r92,fg73r120,fg73r104,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r80,fg73r131],[4,287836816,46089752,146510284,537495760,222978172,280305016,80253480,351777000,74702200,575629748,48180461,15990936,315746912,136164360,2006337]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r66,fg73r91,fg73r92,fg73r104,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r133,fg73r80,fg73r138,fg73r125],[140,10074288560,1613141320,23993836110,7804236020,9810675560,8833712790,6093059210,19232488940,1686316135,559682760,7572659710,79787658,4462472940,28461926,3532106780]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r120,fg73r104,fg73r98,fg73r114,fg73r115,fg73r123,fg73r80,fg73r132],[8,575673632,92179504,22205120,293020568,1224395920,445956344,560610032,80253480,852958400,1311766456,96360922,31981872,780898224,261226160,2006337]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r111,fg73r31,fg73r66,fg73r91,fg73r92,fg73r104,fg73r98,fg73r114,fg73r115,fg73r123,fg73r133,fg73r139,fg73r134],[140,10074288560,1613141320,3171123325,3349114120,17263979560,7804236020,9810675560,14926772000,28472939260,1686316135,559682760,13665718920,106591659,6345140880,314739111]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r91,fg73r92,fg73r94,fg73r95,fg73r97,fg73r98,fg73r117,fg73r114,fg73r115,fg73r139,fg73r140,fg73r135],[20,1439184080,230448760,1030359580,1114890860,1401525080,180150440,1987837920,3126314960,1006800280,1740698140,240902305,79954680,667226260,3266258,56923852]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r91,fg73r92,fg73r94,fg73r95,fg73r97,fg73r98,fg73r117,fg73r114,fg73r115,fg73r133,fg73r139,fg73r136],[20,1439184080,230448760,1478291740,1114890860,1401525080,180150440,3126314960,3695553480,661527840,2085970580,240902305,79954680,31728184,97987740,28461926]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r91,fg73r92,fg73r94,fg73r95,fg73r97,fg73r98,fg73r117,fg73r114,fg73r115,fg73r133,fg73r139,fg73r137],[260,18709393040,2995833880,13810026680,14493581180,18219826040,2341955720,28118847040,41780571520,12157602670,21282922710,3131729965,1039410840,99385206,7535464340,113847704]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r91,fg73r92,fg73r94,fg73r95,fg73r97,fg73r98,fg73r117,fg73r114,fg73r115,fg73r129,fg73r139,fg73r138],[8,575673632,92179504,251636872,445956344,560610032,72060176,530107952,1118012376,454980240,644019128,96360922,31981872,106383544,293020568,2006337]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r66,fg73r91,fg73r92,fg73r122,fg73r104,fg73r107,fg73r98,fg73r114,fg73r115,fg73r123,fg73r129,fg73r141],[4,287836816,46089752,91356040,146574284,222978172,280305016,285053346,426479200,146510284,696009968,48180461,15990936,390449112,180570330,12038022]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r111,fg73r45,fg73r66,fg73r91,fg73r92,fg73r104,fg73r98,fg73r114,fg73r115,fg73r123,fg73r142,fg73r134,fg73r125],[20,1439184080,230448760,2086973815,1772544800,3322290440,1114890860,1401525080,2132396000,5089777660,240902305,79954680,1952245560,1633129,58556981,716220130]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r111,fg73r91,fg73r92,fg73r120,fg73r104,fg73r107,fg73r97,fg73r98,fg73r117,fg73r114,fg73r115,fg73r123,fg73r127],[4,287836816,46089752,331359844,222978172,280305016,120380220,55041680,146510284,371437520,399274648,657875980,48180461,15990936,19011592,12038022]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r66,fg73r91,fg73r92,fg73r104,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r140,fg73r135,fg73r125],[20,1439184080,230448760,1030359580,3075150660,1114890860,1401525080,746779180,1385616820,2747498420,240902305,79954680,566628740,3266258,56923852,667226260]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r66,fg73r91,fg73r92,fg73r120,fg73r104,fg73r107,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r128],[4,287836816,46089752,59561632,507714944,222978172,280305016,120380220,321996184,146510284,104483016,575629748,48180461,15990936,285966096,12038022]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r126,fg73r66,fg73r91,fg73r92,fg73r104,fg73r107,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r142,fg73r136],[44,3166204976,506987272,515072564,6694924790,2452759892,3083355176,4652018430,735399900,39252770,7294968988,529985071,175900296,4255687462,36114066,96304176]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r66,fg73r91,fg73r92,fg73r104,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r142,fg73r137,fg73r125],[500,35979602000,5761219000,21359132840,74039561230,27872271500,35038127000,16184849350,37125050650,64002902020,6022557625,1998867000,11681088350,99385206,234227924,17319933440]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r120,fg73r104,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r131],[4,287836816,46089752,272328720,146510284,401331400,222978172,280305016,80253480,215612640,210866560,575629748,48180461,15990936,179582552,2006337]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r66,fg73r91,fg73r92,fg73r104,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r142,fg73r138,fg73r125],[260,18709393040,2995833880,12699498960,39578020290,14493581180,18219826040,10055717130,17665430870,35717479460,3131729965,1039410840,7713761410,79787658,58556981,8725291880]⟩]
private theorem fg73k9:FQ.allOk 15 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r120,fg73r104,fg73r107,fg73r98,fg73r114,fg73r115,fg73r123,fg73r132],[8,575673632,92179504,22205120,31794408,1224395920,445956344,560610032,80253480,852958400,261226160,1311766456,96360922,31981872,780898224,2006337]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r111,fg73r45,fg73r66,fg73r91,fg73r92,fg73r104,fg73r98,fg73r114,fg73r115,fg73r123,fg73r143,fg73r134,fg73r125],[60,4317552240,691346280,6122105480,5219646660,10097521640,3344672580,4204575240,6397188000,15204007820,722706915,239864040,5856736680,6532516,174037814,2197654260]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r66,fg73r91,fg73r92,fg73r104,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r143,fg73r135,fg73r125],[60,4317552240,691346280,3417704540,9258114560,3344672580,4204575240,2077024640,4320163360,8242495260,722706915,239864040,1536573320,6532516,174037814,2197654260]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r120,fg73r104,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r128],[4,287836816,46089752,352582200,146510284,361204660,222978172,280305016,120380220,175485900,250993300,575629748,48180461,15990936,139455812,12038022]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r104,fg73r107,fg73r98,fg73r114,fg73r115,fg73r123,fg73r143,fg73r136],[20,1439184080,230448760,456780200,470721735,3060989800,1114890860,1401525080,2132396000,261829685,3480049840,240902305,79954680,1952245560,18057033,42133077]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r66,fg73r91,fg73r92,fg73r104,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r143,fg73r137,fg73r125],[380,27344497520,4378526440,17584579760,57184410430,21182926340,26628976520,11704174270,28811349730,48721713700,4577143795,1519138920,8281315910,99385206,174037814,13918476980]⟩,⟨[fg73r89,fg73r90,fg73r103,fg73r45,fg73r66,fg73r91,fg73r92,fg73r104,fg73r97,fg73r98,fg73r114,fg73r115,fg73r123,fg73r143,fg73r138,fg73r125],[400,28783681600,4608975200,21624444840,62300889780,22297817200,28030501600,14426956980,28220963020,54949968400,4818046100,1599093600,10823948180,159575316,87018907,14651028400]⟩,⟨[fg73r144,fg73r145,fg73r111,fg73r31,fg73r91,fg73r146,fg73r101,fg73r93,fg73r104,fg73r147,fg73r148,fg73r149,fg73r109,fg73r150,fg73r123,fg73r151],[12,138269256,561305828,2603852008,334065208,334869308,840915048,72228132,1279437600,863510448,4658810356,3002045308,871450025,47972808,1171347336,2893744508]⟩,⟨[fg73r144,fg73r145,fg73r111,fg73r91,fg73r146,fg73r101,fg73r93,fg73r88,fg73r147,fg73r148,fg73r149,fg73r109,fg73r150,fg73r152,fg73r153,fg73r151],[12,138269256,3165157836,334065208,334869308,840915048,72228132,2558875200,863510448,4658810356,398193300,871450025,47972808,108090264,2603852008,2893744508]⟩,⟨[fg73r144,fg73r145,fg73r111,fg73r31,fg73r91,fg73r146,fg73r101,fg73r93,fg73r88,fg73r104,fg73r147,fg73r148,fg73r149,fg73r154,fg73r155,fg73r156],[12,138269256,561305828,5497596516,334065208,334869308,840915048,72228132,2342694672,108090264,863510448,1765065848,3002045308,2893744508,47721341,47972808]⟩,⟨[fg73r144,fg73r90,fg73r111,fg73r31,fg73r66,fg73r157,fg73r91,fg73r101,fg73r93,fg73r94,fg73r96,fg73r149,fg73r158,fg73r159,fg73r160,fg73r161],[6,431755224,890351898,1971664620,83717327,83717327,334467258,420457524,36114066,54045132,1279437600,2170761270,-95442682,996094554,69134628,23986404]⟩,⟨[fg73r144,fg73r90,fg73r145,fg73r111,fg73r31,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r149,fg73r159,fg73r162,fg73r163,fg73r164,fg73r165],[12,863510448,138269256,3455050336,5497596516,334065208,334869308,840915048,72228132,108090264,3002045308,1992189108,-47721341,47972808,2893744508,2558875200]⟩,⟨[fg73r144,fg73r90,fg73r145,fg73r111,fg73r31,fg73r91,fg73r146,fg73r101,fg73r93,fg73r105,fg73r159,fg73r162,fg73r163,fg73r166,fg73r152,fg73r167],[12,863510448,138269256,3563351136,2495551208,334065208,334869308,840915048,72228132,3002045308,1992189108,-47721341,47972808,443170108,108090264,2893744508]⟩,⟨[fg73r144,fg73r90,fg73r145,fg73r31,fg73r45,fg73r91,fg73r101,fg73r93,fg73r94,fg73r149,fg73r159,fg73r168,fg73r169,fg73r165,fg73r170,fg73r171],[4,287836816,46089752,3430708028,928437240,222978172,280305016,24076044,36030088,2375611420,664063036,-71718665,15990936,852958400,1187827708,334869308]⟩,⟨[fg73r144,fg73r90,fg73r145,fg73r111,fg73r45,fg73r36,fg73r146,fg73r101,fg73r93,fg73r94,fg73r149,fg73r159,fg73r168,fg73r169,fg73r165,fg73r172],[2,143918408,23044876,342058465,716074009,185467841,296956927,140152508,12038022,18015044,251833391,332031518,112619131,7995468,426479200,723436127]⟩,⟨[fg73r173,fg73r90,fg73r45,fg73r126,fg73r91,fg73r146,fg73r92,fg73r93,fg73r106,fg73r107,fg73r97,fg73r101,fg73r102,fg73r174,fg73r152,fg73r175],[2,32921908,157839508,26000,286194040,15424758,60350122,4588124,14016734,44834250,139542158,6535214,3568642,1928094,95996541,84491825]⟩,⟨[fg73r173,fg73r90,fg73r66,fg73r91,fg73r146,fg73r92,fg73r93,fg73r122,fg73r95,fg73r107,fg73r97,fg73r100,fg73r101,fg73r102,fg73r174,fg73r176],[6,98765724,78000,844565386,60291008,181050366,13764372,271723097,18360318,120564016,160842111,-14016734,19605642,10705926,5784282,34514148]⟩,⟨[fg73r173,fg73r90,fg73r45,fg73r126,fg73r66,fg73r146,fg73r92,fg73r93,fg73r104,fg73r107,fg73r100,fg73r101,fg73r102,fg73r174,fg73r123,fg73r177],[1,16460954,790951349,209427594,212868099,150809399,30175061,2294062,31029350,92188204,-143097020,3267607,1784321,964047,25276992,422282693]⟩,⟨[fg73r173,fg73r90,fg73r31,fg73r91,fg73r92,fg73r93,fg73r94,fg73r122,fg73r95,fg73r97,fg73r100,fg73r101,fg73r102,fg73r174,fg73r178,fg73r179],[2,32921908,6000,301618798,60350122,4588124,11504716,70474363,103686690,113902045,15424758,6535214,3568642,1928094,60291008,60259008]⟩,⟨[fg73r173,fg73r90,fg73r119,fg73r91,fg73r92,fg73r93,fg73r104,fg73r107,fg73r97,fg73r98,fg73r100,fg73r101,fg73r102,fg73r174,fg73r123,fg73r180],[2,32921908,40331859,301618798,60350122,4588124,38590167,60285008,23468533,60291008,-44866250,6535214,3568642,1928094,27085451,100648867]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r45,fg73r126,fg73r91,fg73r146,fg73r92,fg73r93,fg73r104,fg73r107,fg73r108,fg73r183,fg73r123,fg73r184],[12,197531448,39211284,21411852,221917972,156000,1689130772,120582016,362100732,27528744,372352200,1106258448,865286416,11568564,303323904,82059033]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r111,fg73r45,fg73r126,fg73r146,fg73r92,fg73r93,fg73r104,fg73r183,fg73r123,fg73r185,fg73r186,fg73r177],[1,16460954,3267607,1784321,120679895,790951349,301615798,150809399,30175061,2294062,31029350,964047,25276992,212868099,46378772,422282693]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r31,fg73r91,fg73r92,fg73r93,fg73r104,fg73r183,fg73r153,fg73r123,fg73r185,fg73r186,fg73r178,fg73r187],[4,65843816,13070428,7137284,12000,603237596,120700244,9176248,124117400,3856188,455608180,101107968,368752816,34705689,120582016,120518016]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r119,fg73r31,fg73r91,fg73r92,fg73r93,fg73r104,fg73r183,fg73r153,fg73r123,fg73r186,fg73r188,fg73r189],[4,65843816,13070428,7137284,368752816,12000,603237596,120700244,9176248,124117400,3856188,455608180,101107968,64851193,368816816,120582016]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r45,fg73r91,fg73r146,fg73r92,fg73r93,fg73r104,fg73r107,fg73r190,fg73r183,fg73r123,fg73r188,fg73r191],[4,65843816,13070428,7137284,650674268,418855188,184382408,120700244,9176248,124117400,368752816,27340011,3856188,101107968,52000,432565208]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r45,fg73r126,fg73r91,fg73r146,fg73r92,fg73r93,fg73r107,fg73r108,fg73r183,fg73r165,fg73r176,fg73r184],[12,197531448,39211284,21411852,221917972,156000,1689130772,120582016,362100732,27528744,1106258448,865286416,11568564,606647808,69028296,82059033]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r126,fg73r91,fg73r146,fg73r92,fg73r93,fg73r107,fg73r183,fg73r153,fg73r165,fg73r185,fg73r176,fg73r186],[12,197531448,39211284,21411852,156000,1689130772,120582016,362100732,27528744,240972032,11568564,643368444,606647808,865286416,69028296,134262571]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r126,fg73r91,fg73r92,fg73r93,fg73r106,fg73r107,fg73r183,fg73r153,fg73r166,fg73r185,fg73r192,fg73r193],[1,16460954,3267607,1784321,13000,150809399,30175061,2294062,64851193,64835193,964047,49053852,2792493,27353011,5752358,34705689]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r119,fg73r31,fg73r91,fg73r92,fg73r93,fg73r88,fg73r183,fg73r153,fg73r185,fg73r194,fg73r195,fg73r196],[1,16460954,3267607,1784321,64835193,3000,150809399,30175061,2294062,50553984,964047,49050852,27353011,30145504,64851193,5752358]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r31,fg73r91,fg73r92,fg73r93,fg73r94,fg73r190,fg73r183,fg73r197,fg73r198,fg73r165,fg73r199,fg73r193],[4,65843816,13070428,7137284,12000,603237596,120700244,9176248,23009432,27353011,3856188,455608180,184408408,248234800,368752816,432643208]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r126,fg73r91,fg73r92,fg73r93,fg73r94,fg73r99,fg73r190,fg73r183,fg73r197,fg73r165,fg73r199,fg73r195],[4,65843816,13070428,7137284,120570016,603237596,120700244,9176248,23009432,120582016,27353011,3856188,-154360668,248234800,368752816,248234800]⟩]
private theorem fg73k10:FQ.allOk 15 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r144,fg73r145,fg73r111,fg73r31,fg73r200,fg73r36,fg73r146,fg73r101,fg73r93,fg73r104,fg73r147,fg73r148,fg73r149,fg73r150,fg73r123,fg73r201,fg73r202],[5,57612190,1001107067,840517354,575422229,52613573,331336288,350381270,30095055,533099000,359796020,1173941343,483622573,19988670,488061390,246689830,575422229]⟩,⟨[fg73r144,fg73r145,fg73r111,fg73r31,fg73r200,fg73r36,fg73r146,fg73r101,fg73r93,fg73r104,fg73r147,fg73r148,fg73r149,fg73r109,fg73r150,fg73r123,fg73r202],[10,115224380,2396917862,1483682844,1446872254,203903078,761348508,700762540,60190110,1066198000,719592040,1953178958,572541418,123344915,39977340,976122780,1446872254]⟩,⟨[fg73r144,fg73r145,fg73r111,fg73r31,fg73r200,fg73r36,fg73r146,fg73r101,fg73r93,fg73r203,fg73r147,fg73r148,fg73r150,fg73r152,fg73r153,fg73r201,fg73r202],[15,172836570,4454188920,1070684343,660068687,157840719,994008864,1051143810,90285165,1066198000,1079388060,3521824029,59966010,135112830,384669719,740069490,1726266687]⟩,⟨[fg73r144,fg73r145,fg73r111,fg73r31,fg73r45,fg73r200,fg73r36,fg73r146,fg73r101,fg73r93,fg73r203,fg73r147,fg73r148,fg73r109,fg73r150,fg73r152,fg73r202],[30,345673140,8908377840,2733424278,414771746,2208220762,611709234,2284045524,2102287620,180570330,2132396000,2158776120,5859536874,370034745,119932020,270225660,4340616762]⟩,⟨[fg73r144,fg73r90,fg73r111,fg73r31,fg73r91,fg73r146,fg73r101,fg73r93,fg73r88,fg73r104,fg73r148,fg73r149,fg73r158,fg73r102,fg73r204,fg73r205,fg73r206],[6,431755224,280652914,1301926004,167032604,167434654,420457524,36114066,1171347336,54045132,1897649954,1501022654,-95442682,69134628,723436127,23986404,723436127]⟩,⟨[fg73r144,fg73r90,fg73r111,fg73r31,fg73r91,fg73r146,fg73r101,fg73r93,fg73r88,fg73r104,fg73r148,fg73r149,fg73r158,fg73r207,fg73r208,fg73r209,fg73r206],[6,431755224,280652914,1301926004,167032604,167434654,420457524,36114066,1171347336,54045132,1897649954,1501022654,-95442682,723436127,69134628,23986404,723436127]⟩,⟨[fg73r144,fg73r90,fg73r111,fg73r31,fg73r91,fg73r146,fg73r101,fg73r93,fg73r88,fg73r104,fg73r148,fg73r149,fg73r158,fg73r210,fg73r208,fg73r211,fg73r206],[6,431755224,280652914,1301926004,167032604,167434654,420457524,36114066,1171347336,54045132,1897649954,1501022654,-95442682,723436127,69134628,23986404,723436127]⟩,⟨[fg73r144,fg73r111,fg73r31,fg73r91,fg73r146,fg73r101,fg73r93,fg73r104,fg73r105,fg73r147,fg73r149,fg73r158,fg73r212,fg73r213,fg73r214,fg73r206,fg73r215],[6,1452000250,130578668,167032604,167434654,420457524,36114066,54045132,1171347336,431755224,329675318,-95442682,69134628,191927262,23986404,723436127,534369479]⟩,⟨[fg73r144,fg73r111,fg73r31,fg73r66,fg73r157,fg73r91,fg73r101,fg73r93,fg73r94,fg73r96,fg73r149,fg73r158,fg73r213,fg73r214,fg73r216,fg73r217,fg73r218],[6,890351898,1971664620,83717327,83717327,334467258,420457524,36114066,54045132,1279437600,2170761270,-95442682,191927262,23986404,69134628,119932020,-431755224]⟩,⟨[fg73r144,fg73r111,fg73r31,fg73r66,fg73r157,fg73r91,fg73r101,fg73r93,fg73r94,fg73r96,fg73r149,fg73r158,fg73r214,fg73r216,fg73r217,fg73r219,fg73r220],[6,890351898,1971664620,83717327,83717327,334467258,420457524,36114066,54045132,1279437600,2170761270,-95442682,23986404,69134628,119932020,-48008854,143918408]⟩,⟨[fg73r144,fg73r111,fg73r31,fg73r157,fg73r91,fg73r101,fg73r93,fg73r94,fg73r106,fg73r96,fg73r147,fg73r149,fg73r158,fg73r214,fg73r206,fg73r216,fg73r221],[5,585813202,1599313863,43739987,278722715,350381270,30095055,45037610,156146713,910051287,199856635,1808967725,-27486664,19988670,99943350,57612190,159939385]⟩,⟨[fg73r144,fg73r90,fg73r45,fg73r200,fg73r36,fg73r146,fg73r101,fg73r93,fg73r94,fg73r203,fg73r148,fg73r149,fg73r222,fg73r223,fg73r224,fg73r102,fg73r225],[12,863510448,9938220964,1659408446,1796923976,2465858492,840915048,72228132,108090264,852958400,3032544584,3563351136,3880600706,-2512366846,1017773251,138269256,47972808]⟩,⟨[fg73r144,fg73r90,fg73r145,fg73r45,fg73r200,fg73r36,fg73r101,fg73r93,fg73r104,fg73r203,fg73r148,fg73r226,fg73r223,fg73r162,fg73r163,fg73r227,fg73r228],[8,575673632,92179504,182400016,87737348,832118436,560610032,48152088,72060176,520598816,1166621036,639037390,-1247373554,176081365,31981872,3014604814,2864811896]⟩,⟨[fg73r144,fg73r90,fg73r111,fg73r31,fg73r45,fg73r200,fg73r36,fg73r146,fg73r101,fg73r93,fg73r94,fg73r203,fg73r148,fg73r223,fg73r229,fg73r102,fg73r209],[60,4317552240,17816755680,5466848556,829543492,4416441524,1223418468,4568091048,4204575240,361140660,540451320,4264792000,7401521508,-8681233524,1208265549,691346280,239864040]⟩,⟨[fg73r144,fg73r90,fg73r145,fg73r31,fg73r36,fg73r101,fg73r93,fg73r94,fg73r226,fg73r223,fg73r159,fg73r168,fg73r169,fg73r230,fg73r165,fg73r231,fg73r153],[2,143918408,23044876,304168082,55945568,140152508,12038022,18015044,83717327,-83717327,164596864,5999331,7995468,1020371056,426479200,677609183,388717782]⟩,⟨[fg73r144,fg73r90,fg73r145,fg73r45,fg73r36,fg73r146,fg73r101,fg73r93,fg73r88,fg73r148,fg73r223,fg73r168,fg73r169,fg73r152,fg73r232,fg73r79,fg73r233],[24,1727020896,276538512,1541553160,1218280528,2556149560,1681830096,144456264,5117750400,3689521744,-3836949980,392192077,95945616,216180528,3836949980,1822282852,7126702272]⟩,⟨[fg73r144,fg73r90,fg73r145,fg73r111,fg73r31,fg73r91,fg73r101,fg73r93,fg73r88,fg73r223,fg73r159,fg73r168,fg73r169,fg73r234,fg73r153,fg73r235,fg73r236],[8,575673632,92179504,2465642644,2974915328,445956344,560610032,30137044,1525766360,90075220,1508276512,91553739,31981872,1660566036,2894348360,18015044,1525766360]⟩,⟨[fg73r144,fg73r90,fg73r45,fg73r200,fg73r91,fg73r101,fg73r237,fg73r203,fg73r149,fg73r238,fg73r239,fg73r159,fg73r240,fg73r102,fg73r241,fg73r235,fg73r242],[48,3454041792,40268135659,1127862227,2675738064,3363660192,180822264,3051532720,3887834283,1152707121,12673714704,3357927948,-2303171148,553077024,191891232,108090264,12239550966]⟩,⟨[fg73r144,fg73r90,fg73r111,fg73r31,fg73r91,fg73r101,fg73r149,fg73r238,fg73r223,fg73r159,fg73r240,fg73r102,fg73r241,fg73r235,fg73r165,fg73r243,fg73r244],[4,287836816,516039988,1692770192,222978172,280305016,1447174180,655050236,1779431948,1602725988,-312479105,46089752,15990936,24076044,732746136,60274088,306098980]⟩,⟨[fg73r144,fg73r90,fg73r45,fg73r91,fg73r101,fg73r149,fg73r223,fg73r245,fg73r159,fg73r240,fg73r102,fg73r241,fg73r235,fg73r246,fg73r165,fg73r243,fg73r247],[8,575673632,13339701260,445956344,560610032,16234049620,240760440,4131108612,18334081400,-4959318111,92179504,31981872,48152088,5355504532,1465492272,120548176,17337439604]⟩,⟨[fg73r144,fg73r90,fg73r111,fg73r31,fg73r91,fg73r101,fg73r149,fg73r223,fg73r159,fg73r240,fg73r102,fg73r241,fg73r235,fg73r246,fg73r165,fg73r243,fg73r248],[4,287836816,473187712,3657920900,222978172,280305016,1447174180,120380220,904823476,102283827,46089752,15990936,24076044,612197960,732746136,60274088,1659051728]⟩,⟨[fg73r144,fg73r90,fg73r45,fg73r91,fg73r101,fg73r237,fg73r149,fg73r238,fg73r223,fg73r159,fg73r240,fg73r102,fg73r241,fg73r235,fg73r246,fg73r165,fg73r247],[16,1151347264,8135786124,891912688,1121220064,60274088,13924482844,6001938924,18246241300,15140979048,-4273141149,184359008,63963744,36030088,2930984544,3051532720,14021669732]⟩,⟨[fg73r144,fg73r90,fg73r111,fg73r31,fg73r91,fg73r101,fg73r237,fg73r149,fg73r223,fg73r159,fg73r240,fg73r102,fg73r241,fg73r235,fg73r246,fg73r165,fg73r248],[4,287836816,533461800,2467507662,222978172,280305016,15068522,1447174180,60106132,784275300,57078261,46089752,15990936,9007522,732746136,762883180,996036760]⟩,⟨[fg73r144,fg73r90,fg73r91,fg73r101,fg73r237,fg73r88,fg73r105,fg73r149,fg73r238,fg73r223,fg73r159,fg73r240,fg73r102,fg73r241,fg73r235,fg73r232,fg73r249],[16,1151347264,891912688,1121220064,60274088,671066545,2380466175,3408230545,2496521491,4224571568,1119309316,-767723716,184359008,63963744,36030088,3505417433,4079850322]⟩,⟨[fg73r144,fg73r90,fg73r111,fg73r31,fg73r91,fg73r101,fg73r237,fg73r105,fg73r223,fg73r245,fg73r159,fg73r240,fg73r102,fg73r241,fg73r235,fg73r166,fg73r250],[4,287836816,2578258036,24296722,222978172,280305016,15068522,1447174180,60106132,199207352,1581104708,-191930929,46089752,15990936,9007522,684291000,931953488]⟩,⟨[fg73r144,fg73r90,fg73r45,fg73r200,fg73r91,fg73r101,fg73r104,fg73r149,fg73r238,fg73r239,fg73r159,fg73r240,fg73r102,fg73r241,fg73r123,fg73r251,fg73r242],[8,575673632,4527509557,597715845,445956344,560610032,852958400,890736413,118985135,1632780376,852185532,-384197770,92179504,31981872,780898224,24076044,1603816146]⟩,⟨[fg73r144,fg73r90,fg73r111,fg73r31,fg73r91,fg73r101,fg73r104,fg73r149,fg73r223,fg73r159,fg73r240,fg73r102,fg73r241,fg73r123,fg73r252,fg73r251,fg73r246],[4,287836816,352807492,1996673864,222978172,280305016,426479200,1447174180,468385204,1600833444,-192098885,46089752,15990936,390449112,348004984,12038022,960202944]⟩,⟨[fg73r144,fg73r90,fg73r31,fg73r91,fg73r101,fg73r104,fg73r149,fg73r238,fg73r239,fg73r245,fg73r159,fg73r240,fg73r102,fg73r241,fg73r123,fg73r253,fg73r254],[4,287836816,520970789,222978172,280305016,426479200,52522003,40126740,485723038,114285518,960698148,-192098885,46089752,15990936,390449112,307479535,12038022]⟩,⟨[fg73r144,fg73r90,fg73r111,fg73r45,fg73r91,fg73r101,fg73r104,fg73r149,fg73r238,fg73r223,fg73r159,fg73r240,fg73r102,fg73r241,fg73r123,fg73r255,fg73r256],[4,287836816,1390224684,886773784,222978172,280305016,426479200,2333947964,961149216,2391629908,1602725988,-312479105,46089752,15990936,390449112,612197960,24076044]⟩,⟨[fg73r144,fg73r90,fg73r145,fg73r111,fg73r45,fg73r91,fg73r101,fg73r237,fg73r104,fg73r203,fg73r149,fg73r238,fg73r223,fg73r239,fg73r159,fg73r257,fg73r258],[4,287836816,46089752,852526368,501221168,222978172,280305016,24076044,36030088,260299408,551265956,191932568,339574340,284207496,575481444,119870753,15990936]⟩,⟨[fg73r144,fg73r90,fg73r145,fg73r111,fg73r45,fg73r91,fg73r101,fg73r237,fg73r104,fg73r203,fg73r149,fg73r238,fg73r223,fg73r239,fg73r159,fg73r156,fg73r259],[4,287836816,46089752,852526368,501221168,222978172,280305016,24076044,36030088,260299408,551265956,191932568,339574340,284207496,575481444,15990936,119870753]⟩,⟨[fg73r144,fg73r145,fg73r111,fg73r31,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r95,fg73r203,fg73r149,fg73r238,fg73r223,fg73r260,fg73r218,fg73r261],[12,138269256,2840425334,2222081280,238622526,430311990,840915048,72228132,108090264,1924905585,1494593595,1125680985,402755183,-286328046,-1054998164,-863510448,47972808]⟩]
private theorem fg73k11:FQ.allOk 16 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r144,fg73r145,fg73r111,fg73r31,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r95,fg73r203,fg73r149,fg73r238,fg73r223,fg73r219,fg73r220,fg73r261],[12,138269256,2840425334,2222081280,238622526,430311990,840915048,72228132,108090264,1924905585,1494593595,1125680985,402755183,-286328046,-767161348,287836816,47972808]⟩,⟨[fg73r144,fg73r145,fg73r111,fg73r31,fg73r200,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r203,fg73r149,fg73r238,fg73r223,fg73r262,fg73r221,fg73r261],[12,138269256,2198790139,2863716475,641635195,238622526,430311990,840915048,72228132,108090264,852958400,1767316180,402755183,-286328046,191487716,863510448,47972808]⟩,⟨[fg73r173,fg73r90,fg73r119,fg73r31,fg73r91,fg73r92,fg73r93,fg73r104,fg73r107,fg73r98,fg73r100,fg73r101,fg73r102,fg73r174,fg73r123,fg73r263,fg73r264],[1,16460954,8431663,23468533,150809399,30175061,2294062,31029350,53611037,30145504,101684275,3267607,1784321,964047,25276992,124117400,62058700]⟩,⟨[fg73r173,fg73r90,fg73r45,fg73r91,fg73r92,fg73r93,fg73r104,fg73r107,fg73r98,fg73r100,fg73r101,fg73r102,fg73r174,fg73r123,fg73r263,fg73r264,fg73r265],[87,1432102998,1212057621,13120417713,2625230307,135783002,2699553450,4600210000,3260662768,8846531925,284281809,155235927,83872089,2199098304,12074221640,4761102980,31900196]⟩,⟨[fg73r173,fg73r90,fg73r45,fg73r91,fg73r146,fg73r92,fg73r93,fg73r104,fg73r107,fg73r100,fg73r101,fg73r102,fg73r174,fg73r123,fg73r263,fg73r264,fg73r266],[201,3308651754,11284404171,26130114391,4182574808,6065187261,28541254,6236899350,17448415984,35006012467,656789007,358648521,193773447,5080675392,39801225136,12330721428,216282604]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r267,fg73r104,fg73r268,fg73r107,fg73r269,fg73r270,fg73r123,fg73r271],[12,197531448,39211284,21411852,967778828,1228344920,194129520,1809712788,362100732,912320928,427409688,9176248,1106258448,283025011,11568564,578611344,912320928]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r45,fg73r66,fg73r91,fg73r92,fg73r94,fg73r95,fg73r107,fg73r97,fg73r269,fg73r270,fg73r264,fg73r272,fg73r273],[4,65843816,13070428,7137284,135089484,413628556,603237596,120700244,23009432,425061096,9164248,336647948,33608673,3856188,197934728,4588124,441750696]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r111,fg73r45,fg73r66,fg73r91,fg73r92,fg73r267,fg73r104,fg73r107,fg73r98,fg73r269,fg73r270,fg73r123,fg73r274],[4,65843816,13070428,7137284,707437784,695283196,64709840,603237596,120700244,45881240,124117400,450914944,395869456,33608673,3856188,101107968,4588124]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r111,fg73r66,fg73r91,fg73r92,fg73r267,fg73r104,fg73r107,fg73r97,fg73r98,fg73r269,fg73r270,fg73r123,fg73r275],[4,65843816,13070428,7137284,176271226,228826478,603237596,120700244,137643720,104709078,359152464,19408322,28819536,33608673,3856188,81699646,4588124]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r111,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r104,fg73r98,fg73r269,fg73r270,fg73r123,fg73r264,fg73r276],[4,65843816,13070428,7137284,118879120,511758236,450914944,87650460,603237596,120700244,124117400,258225736,33608673,3856188,101107968,68821860,4588124]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r111,fg73r45,fg73r66,fg73r91,fg73r92,fg73r267,fg73r104,fg73r107,fg73r98,fg73r269,fg73r270,fg73r123,fg73r277],[12,197531448,39211284,21411852,1342332272,1259987268,469416960,1809712788,362100732,91762480,372352200,1352744832,637033488,100826019,11568564,303323904,2294062]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r111,fg73r45,fg73r66,fg73r91,fg73r92,fg73r267,fg73r104,fg73r107,fg73r98,fg73r269,fg73r270,fg73r123,fg73r278],[12,197531448,39211284,21411852,1434094752,1443512228,469416960,1809712788,362100732,45881240,372352200,1352744832,728795968,100826019,11568564,303323904,1147031]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r94,fg73r95,fg73r97,fg73r98,fg73r269,fg73r270,fg73r279,fg73r273],[4,65843816,13070428,7137284,457524956,221508744,206529580,603237596,120700244,23009432,385750520,316992660,28819536,33608673,3856188,4588124,137643720]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r111,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r267,fg73r104,fg73r98,fg73r269,fg73r270,fg73r123,fg73r274],[4,65843816,13070428,7137284,256522840,695283196,450914944,64709840,603237596,120700244,45881240,124117400,395869456,33608673,3856188,101107968,4588124]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r267,fg73r104,fg73r107,fg73r98,fg73r269,fg73r270,fg73r123,fg73r280],[4,65843816,13070428,7137284,419995756,432150344,156472320,603237596,120700244,45881240,124117400,18764600,212344496,33608673,3856188,101107968,4588124]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r104,fg73r107,fg73r98,fg73r269,fg73r270,fg73r123,fg73r279,fg73r276],[4,65843816,13070428,7137284,374114516,374798794,202353560,603237596,120700244,124117400,30234910,212344496,33608673,3856188,101107968,2294062,2294062]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r267,fg73r104,fg73r107,fg73r98,fg73r269,fg73r270,fg73r123,fg73r277],[12,197531448,39211284,21411852,1259987268,1342332272,469416960,1809712788,362100732,91762480,372352200,10412560,637033488,100826019,11568564,303323904,2294062]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r111,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r267,fg73r104,fg73r98,fg73r269,fg73r270,fg73r123,fg73r278],[12,197531448,39211284,21411852,81349920,1443512228,1352744832,469416960,1809712788,362100732,45881240,372352200,728795968,100826019,11568564,303323904,1147031]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r104,fg73r107,fg73r98,fg73r269,fg73r270,fg73r123,fg73r264,fg73r281],[4,65843816,13070428,7137284,511758236,363328484,87650460,603237596,120700244,124117400,87586460,258225736,33608673,3856188,101107968,68821860,4588124]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r94,fg73r95,fg73r97,fg73r269,fg73r270,fg73r265,fg73r282,fg73r273],[60,987657240,196056420,107059260,3529854600,2116811000,5947508990,9048563940,1810503660,345141480,4910407860,4316964930,504130095,57842820,49483682,19338178,4152076340]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r111,fg73r66,fg73r91,fg73r92,fg73r267,fg73r104,fg73r107,fg73r97,fg73r117,fg73r269,fg73r270,fg73r123,fg73r274],[4,65843816,13070428,7137284,359796186,16481982,603237596,120700244,45881240,75889542,450914944,48227858,395869456,33608673,3856188,52880110,4588124]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r126,fg73r66,fg73r91,fg73r92,fg73r94,fg73r95,fg73r107,fg73r97,fg73r269,fg73r270,fg73r265,fg73r283,fg73r273],[20,329219080,65352140,35686420,375136940,2248509130,3016187980,603501220,115047160,73420860,588309100,657297430,168043365,19280940,3602442,19338178,868340700]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r111,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r104,fg73r98,fg73r269,fg73r270,fg73r123,fg73r265,fg73r284],[44,724281976,143774708,78510124,550629860,5216409436,4822420664,1721195520,6635613556,1327702684,1365291400,2702839376,369695403,42418068,1112187648,13764372,36704992]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r126,fg73r66,fg73r91,fg73r92,fg73r94,fg73r95,fg73r107,fg73r97,fg73r269,fg73r270,fg73r265,fg73r285,fg73r273],[120,1975314480,392112840,214118520,1090530960,14361272790,18097127880,3621007320,690282960,247143380,4883527060,3847093690,1008260190,115685640,79629186,9669089,6757098440]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r126,fg73r66,fg73r91,fg73r92,fg73r94,fg73r95,fg73r107,fg73r97,fg73r269,fg73r270,fg73r265,fg73r286,fg73r273],[260,4279848040,849577820,463923460,1879362630,31551200050,39210443740,7845515860,1495613080,954471180,10645435890,8544866590,2184563745,250652220,182198992,9669089,14962682920]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r94,fg73r95,fg73r97,fg73r269,fg73r270,fg73r266,fg73r282,fg73r273],[100,1646095400,326760700,178432100,8357275100,4187800760,9830042180,15080939900,3017506100,575235800,9668523560,7937196780,840216825,96404700,98967364,15735736,7085072840]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r126,fg73r66,fg73r91,fg73r92,fg73r94,fg73r95,fg73r107,fg73r97,fg73r269,fg73r270,fg73r266,fg73r287,fg73r273],[60,987657240,196056420,107059260,68440870,8121964590,9048563940,1810503660,345141480,220262580,2821897250,1971892290,504130095,57842820,53086124,15735736,3873386040]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r111,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r104,fg73r98,fg73r269,fg73r270,fg73r123,fg73r266,fg73r284],[20,329219080,65352140,35686420,284697230,2558791180,2254574720,782361600,3016187980,603501220,620587000,1291128680,168043365,19280940,505539840,6882186,16058434]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r126,fg73r66,fg73r91,fg73r92,fg73r94,fg73r95,fg73r107,fg73r97,fg73r269,fg73r270,fg73r266,fg73r285,fg73r273],[180,2962971720,588169260,321177780,441358650,24129857730,27145691820,5431510980,1035424440,503430380,8387013070,5836998190,1512390285,173528460,159258372,7867868,11462800760]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r126,fg73r66,fg73r91,fg73r92,fg73r94,fg73r95,fg73r107,fg73r97,fg73r269,fg73r270,fg73r266,fg73r286,fg73r273],[100,1646095400,326760700,178432100,127181230,13536607650,15080939900,3017506100,575235800,367104300,4690048970,3286487150,840216825,96404700,91099496,1966967,6455643400]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r111,fg73r45,fg73r126,fg73r66,fg73r91,fg73r92,fg73r237,fg73r203,fg73r97,fg73r98,fg73r269,fg73r270,fg73r235],[4,65843816,13070428,7137284,217320130,1021177614,336825582,72414990,603237596,120700244,3423890,32185680,47077090,506810176,52098793,3856188,5752358]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r119,fg73r31,fg73r91,fg73r92,fg73r93,fg73r104,fg73r183,fg73r153,fg73r123,fg73r186,fg73r271,fg73r273,fg73r188],[4,65843816,13070428,7137284,368752816,12000,603237596,120700244,9176248,124117400,3856188,455608180,101107968,94996697,120582016,120582016,489398832]⟩]
private theorem fg73k12:FQ.allOk 16 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r45,fg73r91,fg73r146,fg73r92,fg73r93,fg73r237,fg73r104,fg73r107,fg73r190,fg73r183,fg73r123,fg73r263,fg73r264],[236,3884785144,771155252,421099756,10273043292,31633499420,3957518744,7121314396,108833424,432565208,7322926600,21323850936,6048388031,227515092,5965370112,35043917848,17738241528]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r119,fg73r45,fg73r91,fg73r146,fg73r92,fg73r104,fg73r107,fg73r190,fg73r183,fg73r123,fg73r263,fg73r264,fg73r279],[4,65843816,13070428,7137284,42147484,70007540,547749844,55487752,120700244,124117400,303664712,103283649,3856188,101107968,745088824,303722552,4588124]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r119,fg73r45,fg73r91,fg73r146,fg73r92,fg73r104,fg73r107,fg73r190,fg73r183,fg73r123,fg73r263,fg73r264,fg73r265],[12,197531448,39211284,21411852,34679972,485310060,1597368292,212344496,362100732,372352200,1002756616,390143117,11568564,303323904,2464672672,681761456,13764372]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r45,fg73r126,fg73r91,fg73r146,fg73r92,fg73r104,fg73r107,fg73r190,fg73r183,fg73r123,fg73r263,fg73r264,fg73r266],[12,197531448,39211284,21411852,760597500,57082508,1551487052,258225736,362100732,372352200,1037436588,401613427,11568564,303323904,2418791432,727642696,13764372]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r31,fg73r91,fg73r92,fg73r106,fg73r107,fg73r190,fg73r183,fg73r153,fg73r235,fg73r166,fg73r232,fg73r185,fg73r288],[4,65843816,13070428,7137284,27476744,603237596,120700244,671156896,258161736,11175551,3856188,197446444,9176248,514684576,45881240,64709840,13695560]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r91,fg73r92,fg73r93,fg73r106,fg73r107,fg73r183,fg73r153,fg73r235,fg73r166,fg73r232,fg73r185,fg73r193,fg73r289],[3,49382862,9802821,5352963,452428197,90525183,6869186,195073579,194440579,2892141,147265556,13000,9027479,65000,82059033,103857067,17205074]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r119,fg73r31,fg73r45,fg73r91,fg73r92,fg73r88,fg73r183,fg73r235,fg73r232,fg73r194,fg73r195,fg73r290,fg73r184],[4,65843816,13070428,7137284,322871576,440471904,280258556,603237596,120700244,183863440,3856188,9176248,45881240,671156896,735866736,13695560,27353011]⟩,⟨[fg73r173,fg73r90,fg73r181,fg73r182,fg73r31,fg73r91,fg73r92,fg73r88,fg73r183,fg73r153,fg73r235,fg73r232,fg73r185,fg73r194,fg73r195,fg73r290,fg73r186],[4,65843816,13070428,7137284,440471904,603237596,120700244,183863440,3856188,42613020,9176248,45881240,322871576,671156896,412995160,13695560,53364883]⟩,⟨[fg73r291,fg73r292,fg73r293,fg73r111,fg73r45,fg73r91,fg73r146,fg73r101,fg73r93,fg73r104,fg73r294,fg73r295,fg73r149,fg73r190,fg73r296,fg73r123,fg73r151],[12,39211284,21411852,715495236,221917972,1689130772,120582016,362100732,27528744,372352200,197531448,1360036460,1106414448,298380637,11568564,303323904,865286416]⟩,⟨[fg73r291,fg73r292,fg73r293,fg73r111,fg73r45,fg73r91,fg73r146,fg73r101,fg73r93,fg73r88,fg73r294,fg73r295,fg73r149,fg73r190,fg73r296,fg73r152,fg73r151],[12,39211284,21411852,715495236,221917972,1689130772,120582016,362100732,27528744,744704400,197531448,1360036460,1106414448,298380637,11568564,69028296,865286416]⟩,⟨[fg73r291,fg73r292,fg73r293,fg73r111,fg73r31,fg73r91,fg73r146,fg73r101,fg73r93,fg73r88,fg73r104,fg73r294,fg73r295,fg73r149,fg73r154,fg73r155,fg73r297],[12,39211284,21411852,937413208,643368444,1689130772,120582016,362100732,27528744,606647808,69028296,197531448,494750044,884496476,865286416,7008367,11568564]⟩,⟨[fg73r291,fg73r90,fg73r111,fg73r66,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r298,fg73r149,fg73r158,fg73r299,fg73r300,fg73r301,fg73r302,fg73r303],[6,98765724,604214726,178713047,844565386,60291008,181050366,13764372,34514148,186176100,306740116,-14016734,67754061,284033910,19605642,10705926,5784282]⟩]
private theorem fg73k13:FQ.allOk 16 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r144,fg73r90,fg73r111,fg73r31,fg73r45,fg73r200,fg73r36,fg73r146,fg73r101,fg73r93,fg73r94,fg73r203,fg73r148,fg73r158,fg73r102,fg73r304,fg73r205,fg73r305],[60,4317552240,17816755680,5466848556,829543492,4416441524,1223418468,4568091048,4204575240,361140660,540451320,4264792000,7401521508,4833062196,691346280,2170308381,239864040,2170308381]⟩,⟨[fg73r144,fg73r90,fg73r111,fg73r31,fg73r45,fg73r200,fg73r36,fg73r146,fg73r101,fg73r93,fg73r94,fg73r203,fg73r148,fg73r158,fg73r306,fg73r208,fg73r209,fg73r305],[60,4317552240,17816755680,5466848556,829543492,4416441524,1223418468,4568091048,4204575240,361140660,540451320,4264792000,7401521508,4833062196,2170308381,691346280,239864040,2170308381]⟩,⟨[fg73r144,fg73r90,fg73r111,fg73r31,fg73r45,fg73r200,fg73r36,fg73r146,fg73r101,fg73r93,fg73r94,fg73r203,fg73r148,fg73r158,fg73r307,fg73r208,fg73r211,fg73r305],[60,4317552240,17816755680,5466848556,829543492,4416441524,1223418468,4568091048,4204575240,361140660,540451320,4264792000,7401521508,4833062196,2170308381,691346280,239864040,2170308381]⟩,⟨[fg73r144,fg73r111,fg73r31,fg73r200,fg73r146,fg73r101,fg73r93,fg73r94,fg73r203,fg73r298,fg73r147,fg73r149,fg73r158,fg73r308,fg73r309,fg73r213,fg73r310,fg73r305],[9,2386803421,993880454,681109022,501700887,630686286,54171099,81067698,453290866,279641901,647632836,285709931,357933789,127584390,103701942,1422290781,35979606,283599972]⟩,⟨[fg73r291,fg73r292,fg73r293,fg73r111,fg73r45,fg73r311,fg73r91,fg73r146,fg73r101,fg73r93,fg73r104,fg73r294,fg73r295,fg73r149,fg73r296,fg73r123,fg73r201,fg73r312],[5,16338035,8921605,432385586,137220012,134262571,659050298,94996697,150875305,11470310,155146750,82304770,387665097,326743449,4820235,126384960,136765055,134262571]⟩,⟨[fg73r291,fg73r292,fg73r293,fg73r111,fg73r45,fg73r311,fg73r91,fg73r146,fg73r101,fg73r93,fg73r104,fg73r294,fg73r295,fg73r149,fg73r190,fg73r296,fg73r123,fg73r312],[20,65352140,35686420,2057778476,658292092,865286416,2526789148,489398832,603501220,45881240,620587000,329219080,1113012212,978737664,136765055,19280940,505539840,865286416]⟩,⟨[fg73r291,fg73r292,fg73r293,fg73r111,fg73r45,fg73r311,fg73r91,fg73r146,fg73r101,fg73r93,fg73r313,fg73r294,fg73r295,fg73r149,fg73r296,fg73r152,fg73r201,fg73r312],[15,49014105,26764815,1297156758,721953536,92494213,1977150894,284990091,452625915,34410930,310293500,246914310,1162995291,980230347,14460705,86285370,410295165,402787713]⟩,⟨[fg73r291,fg73r292,fg73r293,fg73r111,fg73r45,fg73r311,fg73r91,fg73r146,fg73r101,fg73r93,fg73r313,fg73r294,fg73r295,fg73r149,fg73r190,fg73r296,fg73r152,fg73r312],[60,196056420,107059260,6173335428,3216050276,1354685248,7580367444,1468196496,1810503660,137643720,1241174000,987657240,3339036636,2936212992,410295165,57842820,345141480,2595859248]⟩,⟨[fg73r291,fg73r90,fg73r111,fg73r45,fg73r91,fg73r146,fg73r101,fg73r93,fg73r88,fg73r104,fg73r295,fg73r149,fg73r158,fg73r102,fg73r314,fg73r315,fg73r316,fg73r317],[3,49382862,178873809,55479493,422282693,30145504,90525183,6882186,151661952,17257074,290626253,276603612,-7008367,9802821,5352963,108160802,2892141,108160802]⟩,⟨[fg73r291,fg73r90,fg73r111,fg73r45,fg73r91,fg73r146,fg73r101,fg73r93,fg73r88,fg73r104,fg73r295,fg73r149,fg73r158,fg73r318,fg73r319,fg73r174,fg73r320,fg73r317],[3,49382862,178873809,55479493,422282693,30145504,90525183,6882186,151661952,17257074,290626253,276603612,-7008367,108160802,9802821,5352963,2892141,108160802]⟩,⟨[fg73r291,fg73r90,fg73r111,fg73r45,fg73r91,fg73r146,fg73r101,fg73r93,fg73r88,fg73r104,fg73r295,fg73r149,fg73r158,fg73r321,fg73r319,fg73r322,fg73r323,fg73r317],[3,49382862,178873809,55479493,422282693,30145504,90525183,6882186,151661952,17257074,290626253,276603612,-7008367,108160802,9802821,5352963,2892141,108160802]⟩,⟨[fg73r291,fg73r111,fg73r45,fg73r91,fg73r146,fg73r101,fg73r93,fg73r88,fg73r104,fg73r294,fg73r149,fg73r158,fg73r324,fg73r325,fg73r326,fg73r327,fg73r317,fg73r328],[3,178873809,55479493,422282693,30145504,90525183,6882186,151661952,17257074,49382862,276603612,-7008367,9802821,5352963,25831863,2892141,108160802,78544313]⟩,⟨[fg73r291,fg73r111,fg73r66,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r298,fg73r149,fg73r158,fg73r299,fg73r325,fg73r326,fg73r327,fg73r216,fg73r329,fg73r218],[6,604214726,178713047,844565386,60291008,181050366,13764372,34514148,186176100,306740116,-14016734,67754061,10705926,51663726,5784282,19605642,39627336,-98765724]⟩,⟨[fg73r291,fg73r111,fg73r66,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r298,fg73r149,fg73r158,fg73r299,fg73r325,fg73r327,fg73r216,fg73r329,fg73r330,fg73r220],[6,604214726,178713047,844565386,60291008,181050366,13764372,34514148,186176100,306740116,-14016734,67754061,10705926,5784282,19605642,39627336,-18741818,32921908]⟩,⟨[fg73r291,fg73r111,fg73r66,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r298,fg73r294,fg73r149,fg73r158,fg73r299,fg73r325,fg73r327,fg73r317,fg73r216,fg73r331],[6,524960054,139085711,844565386,60291008,181050366,13764372,34514148,186176100,47101998,385994788,-14016734,28126725,10705926,5784282,39627336,19605642,51663726]⟩,⟨[fg73r291,fg73r90,fg73r293,fg73r45,fg73r311,fg73r146,fg73r101,fg73r93,fg73r94,fg73r313,fg73r295,fg73r149,fg73r332,fg73r222,fg73r333,fg73r334,fg73r102,fg73r335],[12,197531448,21411852,6144691204,130233848,611392860,362100732,27528744,69028296,248234800,1387189404,2421069648,599159964,2292283812,-977628612,537977037,39211284,11568564]⟩,⟨[fg73r291,fg73r90,fg73r292,fg73r293,fg73r45,fg73r311,fg73r91,fg73r101,fg73r93,fg73r94,fg73r313,fg73r295,fg73r149,fg73r332,fg73r333,fg73r336,fg73r337,fg73r338],[6,98765724,19605642,10705926,1085758220,243366606,356499364,181050366,13764372,34514148,124117400,999291132,548339030,274178515,-641662521,103439570,5784282,636794327]⟩,⟨[fg73r291,fg73r90,fg73r292,fg73r293,fg73r111,fg73r31,fg73r91,fg73r146,fg73r101,fg73r93,fg73r104,fg73r313,fg73r149,fg73r333,fg73r300,fg73r336,fg73r337,fg73r339],[12,197531448,39211284,21411852,1937510248,36720636,1621725460,187987328,362100732,27528744,69028296,202215936,412659292,-202215936,163635948,26694289,11568564,528259856]⟩,⟨[fg73r291,fg73r90,fg73r111,fg73r45,fg73r311,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r313,fg73r295,fg73r149,fg73r333,fg73r340,fg73r102,fg73r314,fg73r320],[60,987657240,6173335428,3216050276,1354685248,7580367444,1468196496,1810503660,137643720,345141480,1241174000,2351379396,2936212992,-2595859248,397601373,196056420,107059260,57842820]⟩,⟨[fg73r291,fg73r90,fg73r292,fg73r119,fg73r45,fg73r311,fg73r146,fg73r101,fg73r93,fg73r94,fg73r313,fg73r295,fg73r149,fg73r333,fg73r341,fg73r174,fg73r342,fg73r343],[12,197531448,39211284,1797479892,9739650988,4819157516,1809712788,362100732,27528744,69028296,248234800,9566716812,3619389576,-5067392316,837557019,21411852,11568564,7580367444]⟩,⟨[fg73r291,fg73r90,fg73r292,fg73r111,fg73r31,fg73r91,fg73r146,fg73r101,fg73r93,fg73r104,fg73r313,fg73r149,fg73r333,fg73r300,fg73r341,fg73r174,fg73r342,fg73r344],[12,197531448,39211284,1409250392,36720636,1621725460,187987328,362100732,27528744,69028296,202215936,412659292,-202215936,163635948,26694289,21411852,11568564,528259856]⟩,⟨[fg73r291,fg73r90,fg73r293,fg73r111,fg73r45,fg73r91,fg73r101,fg73r345,fg73r313,fg73r149,fg73r346,fg73r333,fg73r239,fg73r300,fg73r347,fg73r102,fg73r348,fg73r349],[12,197531448,21411852,1295308074,609189126,1809712788,362100732,10271670,190711220,1104630926,481472276,1350262648,170167880,1342704012,-260413455,39211284,11568564,17257074]⟩,⟨[fg73r291,fg73r90,fg73r293,fg73r45,fg73r311,fg73r91,fg73r101,fg73r104,fg73r149,fg73r333,fg73r239,fg73r300,fg73r347,fg73r102,fg73r348,fg73r123,fg73r350,fg73r351],[4,65843816,7137284,1096503293,13658717,603237596,120700244,124117400,464573661,32222523,271884453,253800986,-68314365,13070428,3856188,101107968,4588124,142729567]⟩,⟨[fg73r291,fg73r90,fg73r293,fg73r111,fg73r31,fg73r91,fg73r101,fg73r104,fg73r149,fg73r333,fg73r300,fg73r347,fg73r102,fg73r348,fg73r123,fg73r352,fg73r350,fg73r353],[4,65843816,7137284,308167368,262918972,603237596,120700244,124117400,455608180,174994108,539344156,-68314365,13070428,3856188,101107968,129112868,4588124,285585188]⟩,⟨[fg73r291,fg73r90,fg73r293,fg73r91,fg73r101,fg73r104,fg73r149,fg73r346,fg73r333,fg73r239,fg73r245,fg73r300,fg73r347,fg73r102,fg73r348,fg73r123,fg73r253,fg73r354],[12,197531448,21411852,1809712788,362100732,372352200,761483176,177170080,393866520,294064908,99935388,1046862092,-204943095,39211284,11568564,303323904,295630828,13764372]⟩,⟨[fg73r291,fg73r90,fg73r293,fg73r111,fg73r45,fg73r91,fg73r101,fg73r104,fg73r149,fg73r346,fg73r333,fg73r300,fg73r347,fg73r102,fg73r348,fg73r123,fg73r355,fg73r356],[12,197531448,21411852,937968188,2025903972,1809712788,362100732,372352200,3392728512,938220296,2482887648,1780961932,-342586815,39211284,11568564,303323904,469416960,27528744]⟩,⟨[fg73r291,fg73r90,fg73r292,fg73r293,fg73r111,fg73r45,fg73r91,fg73r101,fg73r94,fg73r345,fg73r313,fg73r149,fg73r346,fg73r333,fg73r239,fg73r300,fg73r357,fg73r358],[12,197531448,39211284,21411852,323159572,1420271604,1809712788,362100732,69028296,27528744,248234800,1766152096,239873240,498913664,193177312,606402188,122356863,11568564]⟩,⟨[fg73r291,fg73r90,fg73r292,fg73r293,fg73r111,fg73r45,fg73r91,fg73r101,fg73r94,fg73r345,fg73r313,fg73r149,fg73r346,fg73r333,fg73r239,fg73r300,fg73r297,fg73r359],[12,197531448,39211284,21411852,323159572,1420271604,1809712788,362100732,69028296,27528744,248234800,1766152096,239873240,498913664,193177312,606402188,11568564,122356863]⟩,⟨[fg73r291,fg73r292,fg73r293,fg73r111,fg73r45,fg73r311,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r313,fg73r149,fg73r346,fg73r333,fg73r360,fg73r218,fg73r361],[12,39211284,21411852,1287680602,86568133,191416775,1675114038,134598750,362100732,27528744,69028296,248234800,666762873,132533791,-42050202,-243699196,-197531448,11568564]⟩,⟨[fg73r291,fg73r292,fg73r293,fg73r111,fg73r45,fg73r311,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r313,fg73r149,fg73r346,fg73r333,fg73r330,fg73r220,fg73r361],[12,39211284,21411852,1287680602,86568133,191416775,1675114038,134598750,362100732,27528744,69028296,248234800,666762873,132533791,-42050202,-177855380,65843816,11568564]⟩,⟨[fg73r291,fg73r292,fg73r293,fg73r111,fg73r45,fg73r311,fg73r91,fg73r101,fg73r93,fg73r94,fg73r313,fg73r149,fg73r346,fg73r332,fg73r333,fg73r362,fg73r331,fg73r361],[12,39211284,21411852,1422279352,86568133,56818025,1540515288,362100732,27528744,69028296,248234800,666762873,132533791,134598750,-42050202,46167748,197531448,11568564]⟩]
private theorem fg73k14:FQ.allOk 17 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r291,fg73r90,fg73r111,fg73r45,fg73r311,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r313,fg73r295,fg73r149,fg73r158,fg73r102,fg73r314,fg73r363,fg73r316,fg73r364],[15,246914310,1543333857,804012569,338671312,1895091861,367049124,452625915,34410930,86285370,310293500,587844849,734053248,397601373,49014105,26764815,162241203,14460705,162241203]⟩,⟨[fg73r291,fg73r90,fg73r111,fg73r45,fg73r311,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r313,fg73r295,fg73r149,fg73r158,fg73r365,fg73r319,fg73r174,fg73r320,fg73r364],[15,246914310,1543333857,804012569,338671312,1895091861,367049124,452625915,34410930,86285370,310293500,587844849,734053248,397601373,162241203,49014105,26764815,14460705,162241203]⟩,⟨[fg73r291,fg73r90,fg73r111,fg73r45,fg73r311,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r313,fg73r295,fg73r149,fg73r158,fg73r366,fg73r319,fg73r322,fg73r323,fg73r364],[15,246914310,1543333857,804012569,338671312,1895091861,367049124,452625915,34410930,86285370,310293500,587844849,734053248,397601373,162241203,49014105,26764815,14460705,162241203]⟩,⟨[fg73r291,fg73r111,fg73r45,fg73r66,fg73r311,fg73r91,fg73r146,fg73r101,fg73r93,fg73r94,fg73r313,fg73r294,fg73r149,fg73r308,fg73r367,fg73r368,fg73r326,fg73r369,fg73r364],[6,560467281,348265939,37756688,112814512,837557019,67299375,181050366,13764372,34514148,124117400,98765724,350487561,71968937,19605642,10705926,288595638,5784282,59232978]⟩]
private theorem fg73k15:FQ.allOk 18 fg73c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF512x68p9ed7eb5a8b:Rules53 .f 512 ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 fg73k8 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz t0 l0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 fg73k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az t0 y0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 fg73k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz hz.hw t0 y0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz hz.hw t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz hz.hw t0 y0 d2x0
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 fg73k2 0 d1x1 d2x0)
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d1x0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d4x0
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 11 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 12 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 13 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 14 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 15 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 16 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 17 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d4x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 19 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 20 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 21 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 22 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d1x2 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 23 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 25 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.cz h.limit ut ez ezr erz hz.hw t0 y0 d1x0 d3x0
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 26 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 27 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 28 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz ut ez ezr erz t0 y0 d1x0 d1x3 d2x0
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 29 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 30 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 31 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 25 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.cz h.limit ut ez ezr erz hz.hw t0 y0 d1x0 d3x0
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz t0 y0 d1x0 d1x3 d2x0
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 30 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
  ·have tf:4*(k-r+w)≤ -512:=by omega
   exact Int.not_lt.mp fun ζ=>FQ.f14 fg73k8 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos um ut uv uk ez kwz tf y0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut cm hg ie z0x1 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 7 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut cm hg ie z0x0 z0x1 d0x0 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut cm hg ie z0x0 z0x1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 7 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut cm hg ie z0x0 z0x1 d0x0 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 8 ζ h.q.hL h.q.he.1 h.bi h.so h.cz h.pay.pos um cm hg ie z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 8 ζ h.q.hL h.q.he.1 h.bi h.so h.cz h.pay.pos um cm hg ie z0x0 z0x1 d0x0 d0x1 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 9 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut cm hg ie gr z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut hg ie hk wax0 wax1 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 10 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ue ie hk g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 3 ζ h.q.he.1 h.q.hi h.q.ha h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hk hs lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 7 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut uv cm ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 8 ζ h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ue ie hk g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 9 ζ h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ue ie hk y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 10 ζ h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 uk ue cm ie hk y d0x0 d1x0 d2x1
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
   ·exact False.elim (FQ.f8 fg73k5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 fg73k5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 11 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (230) with d0x0|d0x0
    ·rcases step53 r (460) with d1x0|d1x0
     ·exact False.elim (FQ.f8 fg73k5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d1x0
     ·rcases step53 r (462) with d2x0|d2x0
      ·exact False.elim (FQ.f9 fg73k6 0 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d0x0 d1x2 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos uv g0x0 wax0 wax1 d1x0 d1x1 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 13 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax3
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·exact False.elim (FQ.f9 fg73k6 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (FQ.f9 fg73k6 2 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 14 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 la high.eq g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact False.elim (FQ.f6 fg73k4 0 h.q.he.2 hg high.eq wax0 d2x0 d3x1 d3x3)
      ·rcases step53 w (666) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 13 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k10 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d1x0 d3x0
     ·rcases step53 k (333) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 fg73k6 3 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x2 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 15 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 d1x1 d1x2 d2x0 d3x0
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f1 fg73k0 0 d1x1 d3x0)
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exact False.elim (FQ.f1 fg73k0 0 d1x1 d4x0)
        ·rcases step53 r (360) with d5x0|d5x0
         ·exact False.elim (FQ.f5 fg73k3 0 hg high.eq wax0 d1x2 d2x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um high.eq g0x0 wax0 wax2 d2x0 d3x1 d4x1 d5x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 17 ζ h.q.hc h.q.hv.1 h.q.ha h.bi h.cz h.pay.floor av ie lm high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.modT (by decide) (170) with d4x0|d4x0
        ·rcases step53 p (658) with d5x0|d5x0
         ·rcases step53 a (1) with d6x0|d6x0
          ·exact False.elim (FQ.f10 fg73k7 0 h.q.he.1 h.q.hi un high.eq g0x0 wax0 d1x1 d2x0 d4x0 d5x0 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 18 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0 d6x0
         ·rcases step53 k (426) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 19 ζ h.q.hc h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 20 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d6x0
        ·rcases step53 k (426) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 21 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 22 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (171) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 23 ζ h.q.hc h.bi h.cz h.pay.floor um uv ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d3x2 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 24 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor uv high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 25 ζ h.q.hc h.q.hv.1 h.q.ha h.bi h.cz ut ie lm high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 27 ζ h.q.hc h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 28 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 28 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 31 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k12 0 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k12 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie lm high.eq g0x0 g0x1 y

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
