import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay72PriceProofF12863x361
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp2d3e4b6751r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp2d3e4b6751r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp2d3e4b6751r2:FQ.R:=.le (.mul (2) (.k 512)) (.v 0)
private noncomputable def lp2d3e4b6751r3:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def lp2d3e4b6751r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp2d3e4b6751r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp2d3e4b6751r6:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp2d3e4b6751r7:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def lp2d3e4b6751r8:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def lp2d3e4b6751r9:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp2d3e4b6751r10:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp2d3e4b6751r11:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp2d3e4b6751r12:FQ.R:=.le (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.neg (.k 512))
private noncomputable def lp2d3e4b6751r13:FQ.R:=.le (.v 1) (.add (.v 2) (.v 4))
private noncomputable def lp2d3e4b6751r14:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 63))
private noncomputable def lp2d3e4b6751r15:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 512))
private noncomputable def lp2d3e4b6751r16:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def lp2d3e4b6751r17:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp2d3e4b6751r18:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lp2d3e4b6751r19:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 64))
private noncomputable def lp2d3e4b6751r20:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp2d3e4b6751r21:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp2d3e4b6751r22:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp2d3e4b6751r23:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 512))
private noncomputable def lp2d3e4b6751r24:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 63))
private noncomputable def lp2d3e4b6751r25:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def lp2d3e4b6751r26:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp2d3e4b6751r27:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 512))
private noncomputable def lp2d3e4b6751r28:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp2d3e4b6751r29:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lp2d3e4b6751r30:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp2d3e4b6751r31:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp2d3e4b6751r32:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp2d3e4b6751r33:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp2d3e4b6751r34:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp2d3e4b6751r35:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp2d3e4b6751r36:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp2d3e4b6751r37:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp2d3e4b6751r38:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp2d3e4b6751r39:FQ.R:=.le (.k 512) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp2d3e4b6751r40:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp2d3e4b6751r41:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp2d3e4b6751r42:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp2d3e4b6751r43:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp2d3e4b6751r44:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def lp2d3e4b6751r45:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp2d3e4b6751r46:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp2d3e4b6751r47:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 512))
private noncomputable def lp2d3e4b6751r48:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def lp2d3e4b6751r49:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp2d3e4b6751r50:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp2d3e4b6751r51:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def lp2d3e4b6751r52:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp2d3e4b6751r53:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 512))
private noncomputable def lp2d3e4b6751r54:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 178))
private noncomputable def lp2d3e4b6751r55:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp2d3e4b6751r56:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp2d3e4b6751r57:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp2d3e4b6751r58:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 512))
private noncomputable def lp2d3e4b6751r59:FQ.R:=.le (.v 8) (.k 358)
private noncomputable def lp2d3e4b6751r60:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp2d3e4b6751r61:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp2d3e4b6751r62:FQ.R:=.le (.k 512) (.v 5)
private noncomputable def lp2d3e4b6751r63:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lp2d3e4b6751r64:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lp2d3e4b6751r65:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 512))
private noncomputable def lp2d3e4b6751r66:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp2d3e4b6751r67:FQ.R:=.le (.v 3) (.k 333)
private noncomputable def lp2d3e4b6751r68:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp2d3e4b6751r69:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp2d3e4b6751r70:FQ.R:=.eq (.v 4) (.k 512)
private noncomputable def lp2d3e4b6751r71:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 512))
private noncomputable def lp2d3e4b6751r72:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp2d3e4b6751r73:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp2d3e4b6751r74:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 170))
private noncomputable def lp2d3e4b6751r75:FQ.R:=.le (.v 8) (.k 1653)
private noncomputable def lp2d3e4b6751r76:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (11629806560) (.sub (.v 0) (.v 1))) (.mul (11629806560) (.v 1))) (.mul (-19752314912) (.v 2))) (.mul (323056670) (.v 3))) (.mul (14676959330) (.sub (.v 4) (.v 5)))) (.mul (-15000000000) (.v 6))) (.mul (-610302487) (.sub (.v 7) (.v 5)))) (.mul (991740508) (.v 8))) (.mul (703332942) (.v 9))) (.mul (1266004396) (.v 10))) (.mul (100) (.v 11))) (.mul (849713096) (.v 12))) (.mul (990179846) (.v 13))) (.mul (76287731) (.v 14))) (.k 0)
private noncomputable def lp2d3e4b6751r77:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp2d3e4b6751r78:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp2d3e4b6751r79:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp2d3e4b6751r80:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp2d3e4b6751r81:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp2d3e4b6751r82:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp2d3e4b6751r83:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp2d3e4b6751r84:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp2d3e4b6751r85:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp2d3e4b6751r86:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp2d3e4b6751r87:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp2d3e4b6751r88:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp2d3e4b6751r89:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp2d3e4b6751r90:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def lp2d3e4b6751r91:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def lp2d3e4b6751r92:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp2d3e4b6751r93:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp2d3e4b6751r94:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp2d3e4b6751r95:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp2d3e4b6751r96:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp2d3e4b6751r97:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp2d3e4b6751r98:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp2d3e4b6751r99:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.neg (.k 2)))
private noncomputable def lp2d3e4b6751r100:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp2d3e4b6751r101:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lp2d3e4b6751r102:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp2d3e4b6751r103:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp2d3e4b6751r104:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def lp2d3e4b6751r105:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp2d3e4b6751r106:FQ.R:=.le (.mul (512) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2d3e4b6751r107:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp2d3e4b6751r108:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp2d3e4b6751r109:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp2d3e4b6751r110:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp2d3e4b6751r111:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp2d3e4b6751r112:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp2d3e4b6751r113:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp2d3e4b6751r114:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp2d3e4b6751r115:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp2d3e4b6751r116:FQ.R:=.le (.mul (2) (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp2d3e4b6751r117:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp2d3e4b6751r118:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp2d3e4b6751r119:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp2d3e4b6751r120:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp2d3e4b6751r121:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp2d3e4b6751r122:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp2d3e4b6751r123:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp2d3e4b6751r124:FQ.R:=.le (.k 512) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2d3e4b6751r125:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp2d3e4b6751r126:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp2d3e4b6751r127:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp2d3e4b6751r128:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp2d3e4b6751r129:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp2d3e4b6751r130:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp2d3e4b6751r131:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp2d3e4b6751r132:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp2d3e4b6751r133:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp2d3e4b6751r134:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp2d3e4b6751r135:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp2d3e4b6751r136:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp2d3e4b6751r137:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp2d3e4b6751r138:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp2d3e4b6751r139:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp2d3e4b6751r140:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp2d3e4b6751r141:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp2d3e4b6751r142:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp2d3e4b6751r143:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp2d3e4b6751r144:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp2d3e4b6751r145:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp2d3e4b6751r146:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp2d3e4b6751r147:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp2d3e4b6751r148:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp2d3e4b6751r149:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp2d3e4b6751r150:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp2d3e4b6751r151:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp2d3e4b6751r152:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp2d3e4b6751r153:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp2d3e4b6751r154:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lp2d3e4b6751r155:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (11629806560) (.sub (.v 0) (.v 1))) (.mul (11629806560) (.v 1))) (.mul (-19752314912) (.v 2))) (.mul (323056670) (.v 3))) (.mul (14676959330) (.sub (.v 4) (.v 5)))) (.mul (-15000000000) (.v 6))) (.mul (-610302487) (.sub (.v 7) (.v 5)))) (.mul (991740508) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (703332942) (.v 9))) (.mul (1266004396) (.v 10))) (.mul (-8658017862) (.v 11))) (.mul (100) (.v 12))) (.mul (849713096) (.v 13))) (.mul (990179846) (.v 14))) (.mul (76287731) (.v 15))) (.k 0)
private noncomputable def lp2d3e4b6751r156:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def lp2d3e4b6751r157:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def lp2d3e4b6751r158:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp2d3e4b6751r159:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def lp2d3e4b6751r160:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def lp2d3e4b6751r161:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp2d3e4b6751r162:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp2d3e4b6751r163:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp2d3e4b6751r164:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp2d3e4b6751r165:FQ.R:=.le (.mul (-15) (.k 512)) (.v 15)
private noncomputable def lp2d3e4b6751r166:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp2d3e4b6751r167:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp2d3e4b6751r168:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp2d3e4b6751r169:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def lp2d3e4b6751r170:FQ.R:=.le (.mul (4) (.k 512)) (.v 13)
private noncomputable def lp2d3e4b6751r171:FQ.R:=.le (.mul (3) (.k 512)) (.v 14)
private noncomputable def lp2d3e4b6751r172:FQ.R:=.le (.mul (30) (.k 512)) (.v 15)
private noncomputable def lp2d3e4b6751r173:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def lp2d3e4b6751r174:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def lp2d3e4b6751r175:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def lp2d3e4b6751r176:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 179))
private noncomputable def lp2d3e4b6751r177:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp2d3e4b6751r178:FQ.R:=.le (.v 7) (.k 666)
private noncomputable def lp2d3e4b6751r179:FQ.R:=.le (.add (.k 666) (.k 1)) (.v 7)
private noncomputable def lp2d3e4b6751r180:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp2d3e4b6751r181:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lp2d3e4b6751r182:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def lp2d3e4b6751r183:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp2d3e4b6751r184:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp2d3e4b6751r185:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 512))) (.v 15)
private noncomputable def lp2d3e4b6751r186:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp2d3e4b6751r187:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp2d3e4b6751r188:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp2d3e4b6751r189:FQ.R:=.le (.neg (.k 512)) (.v 14)
private noncomputable def lp2d3e4b6751r190:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def lp2d3e4b6751r191:FQ.R:=.le (.mul (-10) (.k 512)) (.v 15)
private noncomputable def lp2d3e4b6751r192:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp2d3e4b6751r193:FQ.R:=.le (.v 16) (.mul (2) (.k 512))
private noncomputable def lp2d3e4b6751r194:FQ.R:=.le (.mul (2) (.k 512)) (.v 13)
private noncomputable def lp2d3e4b6751r195:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def lp2d3e4b6751r196:FQ.R:=.le (.v 16) (.mul (3) (.k 512))
private noncomputable def lp2d3e4b6751r197:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def lp2d3e4b6751r198:FQ.R:=.le (.mul (6) (.k 512)) (.v 15)
private noncomputable def lp2d3e4b6751r199:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def lp2d3e4b6751r200:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp2d3e4b6751r201:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def lp2d3e4b6751r202:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp2d3e4b6751r203:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lp2d3e4b6751r204:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp2d3e4b6751r205:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp2d3e4b6751r206:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp2d3e4b6751r207:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def lp2d3e4b6751r208:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp2d3e4b6751r209:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def lp2d3e4b6751r210:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def lp2d3e4b6751r211:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp2d3e4b6751r212:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp2d3e4b6751r213:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp2d3e4b6751r214:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def lp2d3e4b6751r215:FQ.R:=.le (.mul (0) (.k 512)) (.v 15)
private noncomputable def lp2d3e4b6751r216:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def lp2d3e4b6751r217:FQ.R:=.le (.mul (-13) (.k 512)) (.v 15)
private noncomputable def lp2d3e4b6751r218:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def lp2d3e4b6751r219:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp2d3e4b6751r220:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp2d3e4b6751r221:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp2d3e4b6751r222:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp2d3e4b6751r223:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 3)
private noncomputable def lp2d3e4b6751r224:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp2d3e4b6751r225:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp2d3e4b6751r226:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp2d3e4b6751r227:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def lp2d3e4b6751r228:FQ.R:=.le (.mul (-12) (.k 512)) (.v 15)
private noncomputable def lp2d3e4b6751r229:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 170))
private noncomputable def lp2d3e4b6751r230:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def lp2d3e4b6751r231:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp2d3e4b6751r232:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp2d3e4b6751r233:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp2d3e4b6751r234:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp2d3e4b6751r235:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp2d3e4b6751r236:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp2d3e4b6751r237:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp2d3e4b6751r238:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp2d3e4b6751r239:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2d3e4b6751r240:FQ.R:=.le (.mul (-9) (.k 512)) (.v 15)
private noncomputable def lp2d3e4b6751r241:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp2d3e4b6751r242:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2d3e4b6751r243:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def lp2d3e4b6751r244:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def lp2d3e4b6751r245:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 512))
private noncomputable def lp2d3e4b6751r246:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 512))
private noncomputable def lp2d3e4b6751r247:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2d3e4b6751r248:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def lp2d3e4b6751r249:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp2d3e4b6751r250:FQ.R:=.le (.v 17) (.mul (2) (.k 512))
private noncomputable def lp2d3e4b6751r251:FQ.R:=.le (.v 17) (.mul (3) (.k 512))
private noncomputable def lp2d3e4b6751r252:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def lp2d3e4b6751r253:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp2d3e4b6751r254:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp2d3e4b6751c0:List FQ.C:=[⟨[lp2d3e4b6751r0,lp2d3e4b6751r1],[1,1]⟩,⟨[lp2d3e4b6751r1,lp2d3e4b6751r0],[1,1]⟩,⟨[lp2d3e4b6751r2,lp2d3e4b6751r3],[1,1]⟩]
private theorem lp2d3e4b6751k0:FQ.allOk 1 lp2d3e4b6751c0=true:=by decide +kernel
@[reducible] private noncomputable def lp2d3e4b6751c1:List FQ.C:=[⟨[lp2d3e4b6751r0,lp2d3e4b6751r4,lp2d3e4b6751r5],[1,2,1]⟩,⟨[lp2d3e4b6751r6,lp2d3e4b6751r7,lp2d3e4b6751r8],[2,1,1]⟩]
private theorem lp2d3e4b6751k1:FQ.allOk 2 lp2d3e4b6751c1=true:=by decide +kernel
@[reducible] private noncomputable def lp2d3e4b6751c2:List FQ.C:=[⟨[lp2d3e4b6751r9,lp2d3e4b6751r10],[1,1]⟩]
private theorem lp2d3e4b6751k2:FQ.allOk 3 lp2d3e4b6751c2=true:=by decide +kernel
@[reducible] private noncomputable def lp2d3e4b6751c3:List FQ.C:=[⟨[lp2d3e4b6751r6,lp2d3e4b6751r11,lp2d3e4b6751r12,lp2d3e4b6751r13,lp2d3e4b6751r14],[4,4,1,4,4]⟩,⟨[lp2d3e4b6751r15,lp2d3e4b6751r16,lp2d3e4b6751r17,lp2d3e4b6751r18,lp2d3e4b6751r19],[1,4,-4,4,4]⟩]
private theorem lp2d3e4b6751k3:FQ.allOk 5 lp2d3e4b6751c3=true:=by decide +kernel
@[reducible] private noncomputable def lp2d3e4b6751c4:List FQ.C:=[⟨[lp2d3e4b6751r20,lp2d3e4b6751r21,lp2d3e4b6751r22,lp2d3e4b6751r23,lp2d3e4b6751r24],[4,4,4,1,4]⟩,⟨[lp2d3e4b6751r6,lp2d3e4b6751r25,lp2d3e4b6751r26,lp2d3e4b6751r27,lp2d3e4b6751r17,lp2d3e4b6751r28,lp2d3e4b6751r29],[10,12,-6,1,-6,2,10]⟩,⟨[lp2d3e4b6751r6,lp2d3e4b6751r11,lp2d3e4b6751r30,lp2d3e4b6751r31,lp2d3e4b6751r32,lp2d3e4b6751r33],[2,1,1,1,-3,1]⟩]
private theorem lp2d3e4b6751k4:FQ.allOk 6 lp2d3e4b6751c4=true:=by decide +kernel
@[reducible] private noncomputable def lp2d3e4b6751c5:List FQ.C:=[⟨[lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r34,lp2d3e4b6751r35,lp2d3e4b6751r36,lp2d3e4b6751r37,lp2d3e4b6751r38,lp2d3e4b6751r39,lp2d3e4b6751r40],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp2d3e4b6751r20,lp2d3e4b6751r41,lp2d3e4b6751r42,lp2d3e4b6751r35,lp2d3e4b6751r43,lp2d3e4b6751r44,lp2d3e4b6751r45,lp2d3e4b6751r46,lp2d3e4b6751r47],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp2d3e4b6751r20,lp2d3e4b6751r41,lp2d3e4b6751r42,lp2d3e4b6751r35,lp2d3e4b6751r43,lp2d3e4b6751r44,lp2d3e4b6751r45,lp2d3e4b6751r46,lp2d3e4b6751r48],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp2d3e4b6751k5:FQ.allOk 8 lp2d3e4b6751c5=true:=by decide +kernel
@[reducible] private noncomputable def lp2d3e4b6751c6:List FQ.C:=[⟨[lp2d3e4b6751r6,lp2d3e4b6751r11,lp2d3e4b6751r34,lp2d3e4b6751r35,lp2d3e4b6751r49,lp2d3e4b6751r50,lp2d3e4b6751r51,lp2d3e4b6751r52,lp2d3e4b6751r53,lp2d3e4b6751r54],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r42,lp2d3e4b6751r55,lp2d3e4b6751r44,lp2d3e4b6751r56,lp2d3e4b6751r57,lp2d3e4b6751r58,lp2d3e4b6751r59,lp2d3e4b6751r60],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r61,lp2d3e4b6751r62,lp2d3e4b6751r63,lp2d3e4b6751r64,lp2d3e4b6751r65,lp2d3e4b6751r66,lp2d3e4b6751r67,lp2d3e4b6751r68],[56,8,8,8,24,-4,-1,4,20,24]⟩,⟨[lp2d3e4b6751r6,lp2d3e4b6751r11,lp2d3e4b6751r34,lp2d3e4b6751r69,lp2d3e4b6751r70,lp2d3e4b6751r71,lp2d3e4b6751r72,lp2d3e4b6751r73,lp2d3e4b6751r74,lp2d3e4b6751r75],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lp2d3e4b6751k6:FQ.allOk 9 lp2d3e4b6751c6=true:=by decide +kernel
@[reducible] private noncomputable def lp2d3e4b6751c7:List FQ.C:=[⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r20,lp2d3e4b6751r78,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r81,lp2d3e4b6751r82,lp2d3e4b6751r83,lp2d3e4b6751r84,lp2d3e4b6751r85,lp2d3e4b6751r86,lp2d3e4b6751r87,lp2d3e4b6751r88,lp2d3e4b6751r89],[1,991740508,10696431403,100,703332942,1266004396,5123842544,3818939755,8942798299,933359157,16000,-323040670,849713096,990179846,76287731]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r92,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r78,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r85,lp2d3e4b6751r96,lp2d3e4b6751r97,lp2d3e4b6751r98,lp2d3e4b6751r99],[2,1983481016,1699426192,1980359692,22637341682,622239438,622239438,200,1406665884,14066656843,7362658318,28755553124,152575462,11534648051,29653013754,5660149583]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r100,lp2d3e4b6751r78,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r101,lp2d3e4b6751r96,lp2d3e4b6751r97,lp2d3e4b6751r102,lp2d3e4b6751r103,lp2d3e4b6751r98,lp2d3e4b6751r104],[2,1983481016,1699426192,1980359692,23259613120,200,1406665884,14066656843,3975044863,152575462,11534648051,21392894806,30000000000,39504629824,23259581120]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r78,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r96,lp2d3e4b6751r97,lp2d3e4b6751r103,lp2d3e4b6751r98,lp2d3e4b6751r106,lp2d3e4b6751r107],[2,1983481016,1699426192,1980359692,32000,23259613120,200,1406665884,14066656843,152575462,11534648051,30000032000,39504629824,1839858417,1866718314]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r92,lp2d3e4b6751r42,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r78,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r101,lp2d3e4b6751r96,lp2d3e4b6751r97,lp2d3e4b6751r108],[2,1983481016,1699426192,1980359692,8259565120,42235869056,15000016000,15000016000,200,1406665884,14066656843,21740434880,5660149583,152575462,11534648051,43133329686]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r20,lp2d3e4b6751r78,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r101,lp2d3e4b6751r96,lp2d3e4b6751r102,lp2d3e4b6751r109,lp2d3e4b6751r110,lp2d3e4b6751r111,lp2d3e4b6751r112],[2,1983481016,1699426192,1980359692,23259613120,200,1406665884,2532008792,5660149583,152575462,43133329686,39504629824,15000016000,28133313686,30000000000]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r92,lp2d3e4b6751r78,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r85,lp2d3e4b6751r96,lp2d3e4b6751r97,lp2d3e4b6751r113,lp2d3e4b6751r98,lp2d3e4b6751r99],[2,1983481016,1699426192,1980359692,23259581120,200,1406665884,14066656843,6740418880,30000032000,152575462,11534648051,1866718314,32764210944,5660149583]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r20,lp2d3e4b6751r78,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r85,lp2d3e4b6751r96,lp2d3e4b6751r97,lp2d3e4b6751r113,lp2d3e4b6751r103,lp2d3e4b6751r98,lp2d3e4b6751r106],[2,1983481016,1699426192,1980359692,23259581120,200,1406665884,14066656843,32000,152575462,11534648051,1866718314,30000000000,39504629824,1839850417]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r20,lp2d3e4b6751r78,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r114,lp2d3e4b6751r96,lp2d3e4b6751r115,lp2d3e4b6751r109,lp2d3e4b6751r111,lp2d3e4b6751r112,lp2d3e4b6751r116],[1,991740508,849713096,990179846,10696447403,100,703332942,1266004396,933359157,76287731,2746357677,15139238921,14066656843,3679700834,11320299166]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r92,lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r78,lp2d3e4b6751r79,lp2d3e4b6751r85,lp2d3e4b6751r96,lp2d3e4b6751r98,lp2d3e4b6751r111,lp2d3e4b6751r103,lp2d3e4b6751r117],[1,991740508,849713096,990179846,3679700834,7638970007,311119719,311119719,100,703332942,3057477396,76287731,18507836036,11534648051,11320299166,1266004396]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r92,lp2d3e4b6751r20,lp2d3e4b6751r78,lp2d3e4b6751r79,lp2d3e4b6751r118,lp2d3e4b6751r119,lp2d3e4b6751r96,lp2d3e4b6751r98,lp2d3e4b6751r103,lp2d3e4b6751r102,lp2d3e4b6751r120],[1,991740508,849713096,990179846,3679700834,7950089726,100,703332942,7854931217,3679716834,76287731,19752314912,11320299166,2746357677,1266004396]⟩]
private theorem lp2d3e4b6751k7:FQ.allOk 15 lp2d3e4b6751c7=true:=by decide +kernel
@[reducible] private noncomputable def lp2d3e4b6751c8:List FQ.C:=[⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r122,lp2d3e4b6751r123,lp2d3e4b6751r83,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r126],[2,1983481016,1699426192,1980359692,28063122941,92153611450,19470670068,7384981143,200,773663686,3938674676,4993633839,49130814426,6665698529,152575462,633002198]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r78,lp2d3e4b6751r123,lp2d3e4b6751r83,lp2d3e4b6751r84,lp2d3e4b6751r127,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r128,lp2d3e4b6751r126],[6,5950443048,5098278576,5941079076,89323711160,309376822674,76979938668,600,18990053958,4219856622,161740503138,2109934302,23091750331,457726386,773663686,1899006594]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r128,lp2d3e4b6751r97,lp2d3e4b6751r130],[4,3966962032,3398852384,3960719384,7618212068,31316357996,28133309692,400,45933413148,28133313686,55311113720,21954488911,305150924,937777256,23069296102,60000071988]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r83,lp2d3e4b6751r131,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r132,lp2d3e4b6751r133,lp2d3e4b6751r134],[2,1983481016,1699426192,1980359692,302309042,20601631911,200,2532008792,25437974978,26785644332,21852947236,5821678597,152575462,11106873799,703332942,29247077018]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r122,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r135],[36,35702658288,30589671456,35646474456,1412647397352,1148565124516,3600,126599905596,3994,253199823174,526447410288,793200435120,104790202764,2746358316,207623664918,12659990959]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r83,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r136,lp2d3e4b6751r137],[40,39669620320,33988523840,39607193840,4242179030,425607768820,258424454630,4000,300000359940,99090723030,182242413830,116433571940,3051509240,48450547190,7966688577,6099970263]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r94,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r132,lp2d3e4b6751r138],[2,1983481016,1699426192,1980359692,28133353674,35675860342,29247077018,3516660716,200,14066656843,22966706574,5821678597,152575462,11534648051,10549994130,703332942]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r139],[2,1983481016,1699426192,1980359692,9377808554,21609201502,29247077018,14066654846,200,4688886280,14066656843,15933377154,5821678597,152575462,11534648051,117222157]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r140],[4,3966962032,3398852384,3960719384,28133389668,61973948124,58494154036,28133309692,400,4688886280,28133313686,41244526868,11643357194,305150924,23069296102,117222157]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r95,lp2d3e4b6751r83,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r141,lp2d3e4b6751r142,lp2d3e4b6751r134],[80,79339240640,67977047680,79214387680,69865552965,1477849691710,8000,101280351680,569636043540,7216007240,847484295490,232867143880,6103018480,22033347417,6099970263,722000125140]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r141,lp2d3e4b6751r135],[40,39669620320,33988523840,39607193840,1569608089475,1276183240920,4000,140666628340,281333136860,584941500420,881333736920,116433571940,3051509240,230692961020,1997,14066656843]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r83,lp2d3e4b6751r131,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r137],[2,1983481016,1699426192,1980359692,25475841681,8937878443,200,7033329420,8937880440,29247077018,5128776403,15933377154,5821678597,152575462,6405871648,703332942]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r141,lp2d3e4b6751r138],[2,1983481016,1699426192,1980359692,27488780657,14575872082,21099984266,200,14066656843,22213747598,15933377154,5821678597,152575462,11534648051,351666471,351666471]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r83,lp2d3e4b6751r131,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r139],[2,1983481016,1699426192,1980359692,27820284821,8937878443,200,4688886280,8937880440,29247077018,5128776403,15933377154,5821678597,152575462,6405871648,117222157]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r83,lp2d3e4b6751r131,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r140],[4,3966962032,3398852384,3960719384,55640569642,17875756886,400,4688886280,17875760880,58494154036,10257552806,41244526868,11643357194,305150924,12811743296,117222157]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r95,lp2d3e4b6751r83,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r141,lp2d3e4b6751r143,lp2d3e4b6751r134],[40,39669620320,33988523840,39607193840,80682553455,708424994540,4000,50640175840,101818913880,44924855425,332242593800,116433571940,3051509240,7966688577,6099970263,300000359940]⟩]
private theorem lp2d3e4b6751k8:FQ.allOk 16 lp2d3e4b6751c8=true:=by decide +kernel
@[reducible] private noncomputable def lp2d3e4b6751c9:List FQ.C:=[⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r84,lp2d3e4b6751r131,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r144,lp2d3e4b6751r135],[40,39669620320,33988523840,39607193840,931516518940,4000,140666628340,281333136860,584941500420,243242116460,638091620460,116433571940,3051509240,230692961020,1997,14066656843]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r137],[2,1983481016,1699426192,1980359692,7033365414,21609201502,29247077018,14066654846,200,7033329420,14066656843,15933377154,5821678597,152575462,11534648051,703332942]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r94,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r141,lp2d3e4b6751r138],[2,1983481016,1699426192,1980359692,5275033059,14575872082,22213747598,21099984266,200,14066656843,15933377154,5821678597,152575462,11534648051,351666471,351666471]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r94,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r141,lp2d3e4b6751r145],[2,1983481016,1699426192,1980359692,5275033059,14575872082,22213747598,21099984266,200,14066656843,15933377154,5821678597,152575462,11534648051,351666471,351666471]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r95,lp2d3e4b6751r83,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r141,lp2d3e4b6751r146,lp2d3e4b6751r134],[80,79339240640,67977047680,79214387680,222364809540,1355850286450,8000,101280351680,162971359340,69516476640,644151953390,232867143880,6103018480,15933377154,2033323421,559334251460]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r84,lp2d3e4b6751r131,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r141,lp2d3e4b6751r135],[40,39669620320,33988523840,39607193840,931516469015,4000,140666628340,281333136860,584941500420,243242116460,638091620460,116433571940,3051509240,230692961020,1997,14066656843]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r95,lp2d3e4b6751r83,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r141,lp2d3e4b6751r147,lp2d3e4b6751r134],[560,555374684480,475839333760,554500713760,1068556045740,9673951113040,56000,708962461760,1425464794320,689947678580,4651396313200,1630070007160,42721129360,123733580604,6099970263,3956006228640]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r84,lp2d3e4b6751r131,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r147,lp2d3e4b6751r135],[240,238017721920,203931143040,237643163040,5589098953880,24000,843999370640,1687998821160,3509649242160,1459452459120,3828550122160,698601431640,18309055440,1384157766120,1997,84399929076]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r132,lp2d3e4b6751r148],[2,1983481016,1699426192,1980359692,35675860342,25730448302,3516660716,200,14066656843,3516628716,22966706574,5821678597,152575462,11534648051,10549994130,703332942]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r80,lp2d3e4b6751r94,lp2d3e4b6751r83,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r149,lp2d3e4b6751r142,lp2d3e4b6751r134],[80,79339240640,67977047680,79214387680,667213598335,1809251903870,8000,69128175770,32152175910,530514097810,429842937480,232867143880,6103018480,11106873799,17026443881,1058814342730]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r149,lp2d3e4b6751r135],[20,19834810160,16994261920,19803596920,492333089835,638091320910,292470750210,2000,70333433990,140666568430,440666708700,58216785970,1525754620,115346480510,1997,7033327423]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r83,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r136,lp2d3e4b6751r137],[40,39669620320,33988523840,39607193840,429849947850,258424454630,4000,300000359940,99090723030,425607768820,182242413830,116433571940,3051509240,48450547190,7966688577,6099970263]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r149,lp2d3e4b6751r138],[22,21818291176,18693688112,21783956612,494034813922,329134498982,154733203306,2200,154733225273,300617858938,231533784054,64038464567,1678330082,126881128561,2109998826,5626663536]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r140],[4,3966962032,3398852384,3960719384,86627543704,61973948124,28133309692,400,4688886280,28133313686,58494154036,41244526868,11643357194,305150924,23069296102,117222157]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r83,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r144,lp2d3e4b6751r143,lp2d3e4b6751r134],[40,39669620320,33988523840,39607193840,154242359000,125607408880,708424994540,4000,50640175840,101818913880,332242593800,116433571940,3051509240,7966688577,6099970263,300000359940]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r136,lp2d3e4b6751r137],[40,39669620320,33988523840,39607193840,80515759340,514607886220,351666751060,4000,211000242540,281333136860,178000234800,116433571940,3051509240,230692961020,3516682707,10549976133]⟩]
private theorem lp2d3e4b6751k9:FQ.allOk 16 lp2d3e4b6751c9=true:=by decide +kernel
@[reducible] private noncomputable def lp2d3e4b6751c10:List FQ.C:=[⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r94,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r149,lp2d3e4b6751r138],[22,21818291176,18693688112,21783956612,193416954984,329134498982,300617858938,154733203306,2200,154733225273,231533784054,64038464567,1678330082,126881128561,2109998826,5626663536]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r94,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r149,lp2d3e4b6751r145],[22,21818291176,18693688112,21783956612,193416954984,329134498982,300617858938,154733203306,2200,154733225273,231533784054,64038464567,1678330082,126881128561,2109998826,5626663536]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r83,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r149,lp2d3e4b6751r146,lp2d3e4b6751r134],[160,158678481280,135954095360,158428775360,285857104160,636873829540,2950701230210,16000,202560703360,272831461500,1261748278190,465734287760,12206036960,15933377154,6722209701,1543558560360]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r84,lp2d3e4b6751r131,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r146,lp2d3e4b6751r135],[120,119008860960,101965571520,118821581520,2794549476940,12000,421999725260,843999410580,1754824621080,729726229560,1914274981200,349300715820,9154527720,692078883060,1997,42199964538]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r136,lp2d3e4b6751r137],[100,99174050800,84971309600,99017984600,1165746076540,919424757320,10000,567758486020,703332842150,80515759340,364484827660,291083929850,7628773100,576732402550,10804600751,24362046349]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r84,lp2d3e4b6751r131,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r139],[2,1983481016,1699426192,1980359692,2853584394,29247077018,14066654846,200,4688886280,14066656843,6555568600,9377808554,5821678597,152575462,11534648051,117222157]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r83,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r149,lp2d3e4b6751r147,lp2d3e4b6751r134],[1040,1031410128320,883701619840,1029787039840,1723626983020,3265792630880,20087056306000,104000,1316644571840,2647291760880,8638307438800,3027272870440,79339240240,123733580604,20166629103,10705351612440]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r147,lp2d3e4b6751r135],[240,238017721920,203931143040,237643163040,9417649076040,7657100244320,24000,843999370640,1687998821160,3509649242160,5288002581280,698601431640,18309055440,1384157766120,1997,84399929076]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r83,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r150,lp2d3e4b6751r142,lp2d3e4b6751r134],[60,59504430480,50982785760,59410790760,347690684015,1495774850390,6000,75960263760,118374843120,481187126850,211313465120,174650357910,4577263860,11106873799,9993114461,877412310540]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r78,lp2d3e4b6751r129,lp2d3e4b6751r94,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r150,lp2d3e4b6751r135],[20,19834810160,16994261920,19803596920,492333129775,638091420760,292470770180,2000,70333414020,140666568430,440666748640,58216785970,1525754620,115346480510,1997,7033327423]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r83,lp2d3e4b6751r131,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r150,lp2d3e4b6751r138],[10,9917405080,8497130960,9901798460,150237529020,44689392215,1000,44689402200,146235385090,25643882015,114833532870,29108392985,762877310,32029358240,1054999413,2461665297]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r83,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r150,lp2d3e4b6751r143,lp2d3e4b6751r134],[20,19834810160,16994261920,19803596920,10732108025,62803704440,433879383040,2000,25320087920,50909456940,166121296900,58216785970,1525754620,2655562859,4377766561,229667065740]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r94,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r150,lp2d3e4b6751r138],[10,9917405080,8497130960,9901798460,93191794785,178379301710,146235385090,70333274230,1000,70333284215,114833532870,29108392985,762877310,57673240255,1054999413,2461665297]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r94,lp2d3e4b6751r84,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r97,lp2d3e4b6751r150,lp2d3e4b6751r145],[10,9917405080,8497130960,9901798460,93191794785,178379301710,146235385090,70333274230,1000,70333284215,114833532870,29108392985,762877310,57673240255,1054999413,2461665297]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r83,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r150,lp2d3e4b6751r146,lp2d3e4b6751r134],[120,119008860960,101965571520,118821581520,108170313760,464377557860,2471943301410,12000,151920527520,217901410420,952950115790,349300715820,9154527720,15933377154,4377766561,1290447063220]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r105,lp2d3e4b6751r121,lp2d3e4b6751r49,lp2d3e4b6751r78,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r83,lp2d3e4b6751r124,lp2d3e4b6751r125,lp2d3e4b6751r150,lp2d3e4b6751r147,lp2d3e4b6751r134],[800,793392406400,679770476800,792143876800,516839652220,2512148177600,17355175321600,80000,1012803516800,2036378277600,6644851876000,2328671438800,61030184800,123733580604,13133299683,9186682629600]⟩]
private theorem lp2d3e4b6751k10:FQ.allOk 16 lp2d3e4b6751c10=true:=by decide +kernel
@[reducible] private noncomputable def lp2d3e4b6751c11:List FQ.C:=[⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r78,lp2d3e4b6751r122,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r101,lp2d3e4b6751r96,lp2d3e4b6751r97,lp2d3e4b6751r151,lp2d3e4b6751r132],[2,1983481016,1699426192,1980359692,21302499882,9093738206,5780014346,5780014346,200,1406665884,14066656843,28593334116,13435148649,152575462,11534648051,60793326644,31099996264]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r78,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r101,lp2d3e4b6751r96,lp2d3e4b6751r97,lp2d3e4b6751r98,lp2d3e4b6751r151,lp2d3e4b6751r132,lp2d3e4b6751r141],[2,1983481016,1699426192,1980359692,11302917112,2966682578,2966682578,200,14066656843,26483335290,13435148649,152575462,11534648051,1154564222,83299980788,31099996264,703332942]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r92,lp2d3e4b6751r42,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r78,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r101,lp2d3e4b6751r96,lp2d3e4b6751r97,lp2d3e4b6751r151,lp2d3e4b6751r132,lp2d3e4b6751r149],[2,1983481016,1699426192,1980359692,4269587692,3953620646,5311125718,5311125718,200,14066656843,22213747598,17537924144,152575462,11534648051,95022196488,19377780564,703332942]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r78,lp2d3e4b6751r94,lp2d3e4b6751r95,lp2d3e4b6751r101,lp2d3e4b6751r96,lp2d3e4b6751r97,lp2d3e4b6751r151,lp2d3e4b6751r132,lp2d3e4b6751r150],[2,1983481016,1699426192,1980359692,20364722626,2763741728,7655568858,7655568858,200,14066656843,26483335290,18124034929,152575462,11534648051,92677753348,21722223704,703332942]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r92,lp2d3e4b6751r20,lp2d3e4b6751r78,lp2d3e4b6751r79,lp2d3e4b6751r119,lp2d3e4b6751r101,lp2d3e4b6751r96,lp2d3e4b6751r98,lp2d3e4b6751r126,lp2d3e4b6751r152,lp2d3e4b6751r153,lp2d3e4b6751r154],[20,19834810160,16994261920,19803596920,229666715785,45129065944,2000,1997,862666593720,56601495830,1525754620,395046298240,14066656843,722000025290,70333284215,30946539452]⟩,⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r92,lp2d3e4b6751r20,lp2d3e4b6751r78,lp2d3e4b6751r79,lp2d3e4b6751r118,lp2d3e4b6751r85,lp2d3e4b6751r96,lp2d3e4b6751r98,lp2d3e4b6751r126,lp2d3e4b6751r153,lp2d3e4b6751r103,lp2d3e4b6751r113],[1,991740508,849713096,990179846,2097195339,10482098518,100,386831843,10901645853,16339760794,76287731,19752314912,316501099,1582505495,11320299166,19923425097]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r156,lp2d3e4b6751r157,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r158,lp2d3e4b6751r159,lp2d3e4b6751r160,lp2d3e4b6751r161,lp2d3e4b6751r162,lp2d3e4b6751r163,lp2d3e4b6751r164,lp2d3e4b6751r165],[1,849713096,990179846,7589979814,18555246741,161528335,100,703332942,1266004396,11534648051,991740508,6561907824,7571553521,161528335,14228185178,287245817,76287731]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r119,lp2d3e4b6751r166,lp2d3e4b6751r161,lp2d3e4b6751r167,lp2d3e4b6751r168,lp2d3e4b6751r169,lp2d3e4b6751r170,lp2d3e4b6751r171,lp2d3e4b6751r172],[6,5950443048,80340104202,40203836073,600,4219997652,7596026376,1938340020,33634774143,9659925798,1220604974,51985771889,51948107172,5098278576,5941079076,457726386]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r156,lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r169,lp2d3e4b6751r173,lp2d3e4b6751r89,lp2d3e4b6751r174,lp2d3e4b6751r175,lp2d3e4b6751r111,lp2d3e4b6751r98,lp2d3e4b6751r176],[1,991740508,849713096,10696447403,311119719,311119719,100,703332942,1266004396,8658017862,74795692,990179846,76287731,29377781562,14066656843,18507836036,15000005000]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r156,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r169,lp2d3e4b6751r173,lp2d3e4b6751r89,lp2d3e4b6751r174,lp2d3e4b6751r111,lp2d3e4b6751r98,lp2d3e4b6751r177,lp2d3e4b6751r178],[2,1983481016,1699426192,60000042000,23259613120,200,1406665884,2532008792,17316035724,-161528335,1980359692,152575462,28133313686,39504629824,30000032000,1866718314]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r156,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r161,lp2d3e4b6751r169,lp2d3e4b6751r173,lp2d3e4b6751r89,lp2d3e4b6751r174,lp2d3e4b6751r111,lp2d3e4b6751r179],[2,1983481016,1699426192,8259575120,42235869056,15000016000,15000016000,200,1406665884,2532008792,21740434880,17316035724,7338479665,1980359692,152575462,28133313686,43133329686]⟩]
private theorem lp2d3e4b6751k11:FQ.allOk 16 lp2d3e4b6751c11=true:=by decide +kernel
@[reducible] private noncomputable def lp2d3e4b6751c12:List FQ.C:=[⟨[lp2d3e4b6751r76,lp2d3e4b6751r77,lp2d3e4b6751r90,lp2d3e4b6751r91,lp2d3e4b6751r20,lp2d3e4b6751r78,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r180,lp2d3e4b6751r95,lp2d3e4b6751r96,lp2d3e4b6751r97,lp2d3e4b6751r98,lp2d3e4b6751r106,lp2d3e4b6751r130,lp2d3e4b6751r181,lp2d3e4b6751r182],[4,3966962032,3398852384,3960719384,106519226240,400,2813331768,28133313686,3733436628,60000000000,305150924,23069296102,19009259648,4613075991,3733436628,3733436628,63733500628]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r156,lp2d3e4b6751r157,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r183,lp2d3e4b6751r118,lp2d3e4b6751r94,lp2d3e4b6751r184,lp2d3e4b6751r119,lp2d3e4b6751r159,lp2d3e4b6751r160,lp2d3e4b6751r161,lp2d3e4b6751r185,lp2d3e4b6751r186],[4,3398852384,3960719384,44325885192,57842409486,400,66974091,2746357677,1209790421,5064017584,2746357677,36689728752,3966962032,59897283912,62746377677,305150924,45281196664]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r156,lp2d3e4b6751r157,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r187,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r184,lp2d3e4b6751r159,lp2d3e4b6751r160,lp2d3e4b6751r161,lp2d3e4b6751r101,lp2d3e4b6751r185,lp2d3e4b6751r188],[15,12745696440,14852697690,190249137419,65797659568,59066704843,47800125471,47800125471,1500,10549994130,18990065940,70333284215,14876107620,143805817806,34750937581,10101124608,1144315965,129399989058]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r158,lp2d3e4b6751r160,lp2d3e4b6751r161,lp2d3e4b6751r167,lp2d3e4b6751r88,lp2d3e4b6751r189,lp2d3e4b6751r190,lp2d3e4b6751r191,lp2d3e4b6751r192],[1,991740508,8026817015,3291858826,161528335,161528335,100,703332942,1266004396,11534648051,20097535262,6973187985,149591384,849713096,990179846,7188888281,76287731,7188888281]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r158,lp2d3e4b6751r160,lp2d3e4b6751r161,lp2d3e4b6751r167,lp2d3e4b6751r193,lp2d3e4b6751r194,lp2d3e4b6751r89,lp2d3e4b6751r195,lp2d3e4b6751r192],[1,991740508,8026817015,3291858826,161528335,161528335,100,703332942,1266004396,11534648051,20097535262,6973187985,149591384,7188888281,849713096,990179846,76287731,7188888281]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r158,lp2d3e4b6751r160,lp2d3e4b6751r161,lp2d3e4b6751r167,lp2d3e4b6751r196,lp2d3e4b6751r194,lp2d3e4b6751r197,lp2d3e4b6751r198,lp2d3e4b6751r192],[1,991740508,8026817015,3291858826,161528335,161528335,100,703332942,1266004396,11534648051,20097535262,6973187985,149591384,7188888281,849713096,990179846,76287731,7188888281]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r158,lp2d3e4b6751r159,lp2d3e4b6751r161,lp2d3e4b6751r167,lp2d3e4b6751r199,lp2d3e4b6751r200,lp2d3e4b6751r201,lp2d3e4b6751r202,lp2d3e4b6751r192,lp2d3e4b6751r203],[1,8026817015,3291858826,161528335,161528335,100,703332942,1266004396,11534648051,991740508,6973187985,149591384,849713096,990179846,1219049034,76287731,7188888281,4967556684]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r119,lp2d3e4b6751r166,lp2d3e4b6751r161,lp2d3e4b6751r167,lp2d3e4b6751r168,lp2d3e4b6751r200,lp2d3e4b6751r201,lp2d3e4b6751r202,lp2d3e4b6751r204,lp2d3e4b6751r205,lp2d3e4b6751r206],[6,80340104202,40203836073,600,4219997652,7596026376,1938340020,33634774143,9659925798,1220604974,51985771889,5941079076,7314294204,457726386,5098278576,8229711006,-5950443048]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r119,lp2d3e4b6751r166,lp2d3e4b6751r161,lp2d3e4b6751r167,lp2d3e4b6751r168,lp2d3e4b6751r200,lp2d3e4b6751r202,lp2d3e4b6751r204,lp2d3e4b6751r205,lp2d3e4b6751r207,lp2d3e4b6751r208],[6,80340104202,40203836073,600,4219997652,7596026376,1938340020,33634774143,9659925798,1220604974,51985771889,5941079076,457726386,5098278576,8229711006,-5330813188,1983481016]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r119,lp2d3e4b6751r166,lp2d3e4b6751r161,lp2d3e4b6751r167,lp2d3e4b6751r168,lp2d3e4b6751r200,lp2d3e4b6751r202,lp2d3e4b6751r192,lp2d3e4b6751r204,lp2d3e4b6751r209,lp2d3e4b6751r210],[6,47421260178,56663258085,600,4219997652,7596026376,1938340020,33634774143,42578769822,1220604974,35526349877,5941079076,457726386,8229711006,5098278576,1363851156,5950443048]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r157,lp2d3e4b6751r42,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r94,lp2d3e4b6751r184,lp2d3e4b6751r160,lp2d3e4b6751r161,lp2d3e4b6751r211,lp2d3e4b6751r212,lp2d3e4b6751r213,lp2d3e4b6751r214,lp2d3e4b6751r88,lp2d3e4b6751r215],[6,5950443048,5941079076,253354415097,99020109107,7499137133,600,4219997652,7596026376,23069296102,85711457006,135760515987,45760485987,85348932329,-68829782089,26145226555,5098278576,457726386]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r156,lp2d3e4b6751r157,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r184,lp2d3e4b6751r160,lp2d3e4b6751r161,lp2d3e4b6751r211,lp2d3e4b6751r213,lp2d3e4b6751r216,lp2d3e4b6751r217],[5,4958702540,4248565480,4950899230,83105280754,2243651575,31866750314,500,3516664710,6330021980,11266579372,27199954529,42976570062,7828119403,15933375157,-43133329686,7562866741,381438655]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r184,lp2d3e4b6751r160,lp2d3e4b6751r161,lp2d3e4b6751r211,lp2d3e4b6751r213,lp2d3e4b6751r218,lp2d3e4b6751r88,lp2d3e4b6751r189,lp2d3e4b6751r195],[5,4958702540,83105280754,2243651575,31866750314,500,3516664710,6330021980,11266579372,27199954529,42976570062,7828119403,15933375157,-43133329686,7562866741,4248565480,4950899230,381438655]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r156,lp2d3e4b6751r20,lp2d3e4b6751r87,lp2d3e4b6751r80,lp2d3e4b6751r183,lp2d3e4b6751r161,lp2d3e4b6751r213,lp2d3e4b6751r169,lp2d3e4b6751r173,lp2d3e4b6751r89,lp2d3e4b6751r174,lp2d3e4b6751r111,lp2d3e4b6751r109,lp2d3e4b6751r219,lp2d3e4b6751r177],[2,1983481016,1699426192,71059714594,200,2532008792,1406665884,91406743878,18746708922,54809453568,-2974860103,1980359692,152575462,28133313686,-51902114054,17340043038,60000067994]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r156,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r118,lp2d3e4b6751r158,lp2d3e4b6751r160,lp2d3e4b6751r213,lp2d3e4b6751r173,lp2d3e4b6751r89,lp2d3e4b6751r174,lp2d3e4b6751r220,lp2d3e4b6751r221,lp2d3e4b6751r67,lp2d3e4b6751r222],[24,23801772192,20393114304,93038452480,93038452480,2400,16879990608,235698016264,101901747968,222845788024,-215319108356,34231978891,23764316304,1830905544,30384105504,215319108356,41395629316,360000120000]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r156,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r118,lp2d3e4b6751r213,lp2d3e4b6751r169,lp2d3e4b6751r173,lp2d3e4b6751r89,lp2d3e4b6751r174,lp2d3e4b6751r221,lp2d3e4b6751r223,lp2d3e4b6751r98,lp2d3e4b6751r224],[8,7933924064,6797704768,132660083960,214574874496,800,3094654744,87213166824,-30946539452,7371063992,21617283797,7921438768,610301848,43606583412,190333940228,158018519296,2532008792]⟩]
private theorem lp2d3e4b6751k12:FQ.allOk 17 lp2d3e4b6751c12=true:=by decide +kernel
@[reducible] private noncomputable def lp2d3e4b6751c13:List FQ.C:=[⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r157,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r87,lp2d3e4b6751r183,lp2d3e4b6751r184,lp2d3e4b6751r161,lp2d3e4b6751r225,lp2d3e4b6751r213,lp2d3e4b6751r226,lp2d3e4b6751r169,lp2d3e4b6751r227,lp2d3e4b6751r88,lp2d3e4b6751r228,lp2d3e4b6751r224],[2,1983481016,1980359692,26718747756,13444639492,200,773663686,7267763902,22799759294,15579822374,43410377896,5720436530,41817502020,-8038877687,1699426192,152575462,633002198]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r157,lp2d3e4b6751r187,lp2d3e4b6751r87,lp2d3e4b6751r94,lp2d3e4b6751r160,lp2d3e4b6751r161,lp2d3e4b6751r225,lp2d3e4b6751r213,lp2d3e4b6751r226,lp2d3e4b6751r227,lp2d3e4b6751r88,lp2d3e4b6751r228,lp2d3e4b6751r97,lp2d3e4b6751r229,lp2d3e4b6751r230],[28,27768734224,27725035688,359095698320,2800,196933195802,301192001110,59595171036,87287447697,-97233355229,123367411625,-2261396690,23791966688,2136056468,161485072714,447692416661,19693322376]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r157,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r87,lp2d3e4b6751r94,lp2d3e4b6751r161,lp2d3e4b6751r213,lp2d3e4b6751r169,lp2d3e4b6751r227,lp2d3e4b6751r88,lp2d3e4b6751r228,lp2d3e4b6751r97,lp2d3e4b6751r231,lp2d3e4b6751r232,lp2d3e4b6751r233],[2,1983481016,1980359692,4562035022,33224259380,200,14066656843,39504629824,18516682707,54349401138,-7194857755,1699426192,152575462,11534648051,11483353287,703332942,25550008133]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r157,lp2d3e4b6751r92,lp2d3e4b6751r87,lp2d3e4b6751r94,lp2d3e4b6751r225,lp2d3e4b6751r213,lp2d3e4b6751r234,lp2d3e4b6751r169,lp2d3e4b6751r227,lp2d3e4b6751r88,lp2d3e4b6751r228,lp2d3e4b6751r97,lp2d3e4b6751r235,lp2d3e4b6751r236,lp2d3e4b6751r98],[6,5950443048,5941079076,74911741373,600,42199970529,51100004284,132200024592,11982,111948187148,-21584573265,5098278576,457726386,34603944153,43870615527,2109998826,204584481519]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r157,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r87,lp2d3e4b6751r94,lp2d3e4b6751r161,lp2d3e4b6751r225,lp2d3e4b6751r213,lp2d3e4b6751r169,lp2d3e4b6751r227,lp2d3e4b6751r88,lp2d3e4b6751r228,lp2d3e4b6751r97,lp2d3e4b6751r237,lp2d3e4b6751r238],[6,5950443048,5941079076,67425486034,222427176738,600,42199970529,340941066210,107366651626,300999978600,224481457868,-42684561525,5098278576,457726386,34603944153,42199964538,4219997652]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r156,lp2d3e4b6751r157,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r87,lp2d3e4b6751r183,lp2d3e4b6751r184,lp2d3e4b6751r161,lp2d3e4b6751r225,lp2d3e4b6751r213,lp2d3e4b6751r226,lp2d3e4b6751r169,lp2d3e4b6751r239,lp2d3e4b6751r240,lp2d3e4b6751r241],[54,53553987432,45884507184,53469711684,1170083068734,209740043846,5400,34181965680,240539779214,1097724859506,234552557886,516289926064,172175847854,561902585132,110705328285,4119537474,3798013188]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r156,lp2d3e4b6751r157,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r87,lp2d3e4b6751r94,lp2d3e4b6751r161,lp2d3e4b6751r213,lp2d3e4b6751r226,lp2d3e4b6751r169,lp2d3e4b6751r239,lp2d3e4b6751r240,lp2d3e4b6751r97,lp2d3e4b6751r231,lp2d3e4b6751r232],[6,5950443048,5098278576,5941079076,11158850674,155827303190,600,42199970529,69941127598,30000039988,51100016266,111948187148,21584573265,457726386,34603944153,8900051728,2109998826]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r156,lp2d3e4b6751r157,lp2d3e4b6751r92,lp2d3e4b6751r87,lp2d3e4b6751r94,lp2d3e4b6751r161,lp2d3e4b6751r225,lp2d3e4b6751r213,lp2d3e4b6751r226,lp2d3e4b6751r234,lp2d3e4b6751r169,lp2d3e4b6751r239,lp2d3e4b6751r240,lp2d3e4b6751r97,lp2d3e4b6751r236],[12,11900886096,10196557152,11882158152,62082251692,1200,84399941058,175482462108,29227373630,45482144370,36486317469,36486341433,223896374296,43169146530,915452772,69207888306,4219997652]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r156,lp2d3e4b6751r157,lp2d3e4b6751r105,lp2d3e4b6751r42,lp2d3e4b6751r87,lp2d3e4b6751r94,lp2d3e4b6751r161,lp2d3e4b6751r225,lp2d3e4b6751r213,lp2d3e4b6751r169,lp2d3e4b6751r239,lp2d3e4b6751r240,lp2d3e4b6751r97,lp2d3e4b6751r237,lp2d3e4b6751r238],[6,5950443048,5098278576,5941079076,67425486034,222427176738,600,42199970529,340941066210,107366651626,300999978600,224481457868,42684561525,457726386,34603944153,42199964538,4219997652]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r156,lp2d3e4b6751r157,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r87,lp2d3e4b6751r183,lp2d3e4b6751r94,lp2d3e4b6751r184,lp2d3e4b6751r161,lp2d3e4b6751r225,lp2d3e4b6751r213,lp2d3e4b6751r226,lp2d3e4b6751r169,lp2d3e4b6751r165,lp2d3e4b6751r242],[6,5950443048,5098278576,5941079076,159971333898,26821128194,600,4219997652,7596026376,23069296102,109309384874,15089357222,26418773216,29821353550,44428224716,457726386,8924580309]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r156,lp2d3e4b6751r157,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r184,lp2d3e4b6751r161,lp2d3e4b6751r211,lp2d3e4b6751r213,lp2d3e4b6751r243,lp2d3e4b6751r206,lp2d3e4b6751r244,lp2d3e4b6751r245],[5,4248565480,4950899230,83105280754,2243651575,31866750314,500,3516664710,6330021980,11266579372,27199954529,7828119403,15933375157,-43133329686,-47935272602,-4958702540,381438655,7562866741]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r157,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r184,lp2d3e4b6751r161,lp2d3e4b6751r211,lp2d3e4b6751r213,lp2d3e4b6751r243,lp2d3e4b6751r206,lp2d3e4b6751r244,lp2d3e4b6751r246,lp2d3e4b6751r88],[5,4950899230,83105280754,2243651575,31866750314,500,3516664710,6330021980,11266579372,27199954529,7828119403,15933375157,-43133329686,-47935272602,-4958702540,381438655,7562866741,4248565480]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r156,lp2d3e4b6751r157,lp2d3e4b6751r42,lp2d3e4b6751r121,lp2d3e4b6751r87,lp2d3e4b6751r183,lp2d3e4b6751r94,lp2d3e4b6751r184,lp2d3e4b6751r161,lp2d3e4b6751r225,lp2d3e4b6751r213,lp2d3e4b6751r226,lp2d3e4b6751r243,lp2d3e4b6751r206,lp2d3e4b6751r244,lp2d3e4b6751r247],[6,5098278576,5941079076,159971333898,26821128194,600,4219997652,7596026376,23069296102,109309384874,15089357222,26418773216,29821353550,38477781668,-5950443048,457726386,8924580309]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r156,lp2d3e4b6751r157,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r11,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r184,lp2d3e4b6751r225,lp2d3e4b6751r211,lp2d3e4b6751r213,lp2d3e4b6751r226,lp2d3e4b6751r207,lp2d3e4b6751r208,lp2d3e4b6751r244],[21,17843975016,20793776766,334871355268,108298268013,6784190070,2100,14769991782,26586092316,33229018437,109542937380,16479155233,3392095035,-63497566716,72921823908,-24977746374,6942183556,1602042351]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r156,lp2d3e4b6751r157,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r187,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r184,lp2d3e4b6751r225,lp2d3e4b6751r213,lp2d3e4b6751r226,lp2d3e4b6751r209,lp2d3e4b6751r210,lp2d3e4b6751r244],[24,20393114304,23764316304,377251106055,129228463409,14953019519,3876680040,3876680040,2400,16879990608,30384105504,112533254744,17250986055,-75733316098,86503895746,12678147728,23801772192,1830905544]⟩]
private theorem lp2d3e4b6751k13:FQ.allOk 17 lp2d3e4b6751c13=true:=by decide +kernel
@[reducible] private noncomputable def lp2d3e4b6751c14:List FQ.C:=[⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r187,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r184,lp2d3e4b6751r160,lp2d3e4b6751r167,lp2d3e4b6751r88,lp2d3e4b6751r189,lp2d3e4b6751r248,lp2d3e4b6751r191,lp2d3e4b6751r249],[10,9917405080,150000050000,20697814658,16210511508,1615283350,1615283350,1000,7033329420,12660043960,69501875162,70056147864,85953140124,30251466964,8497130960,9901798460,21566664843,762877310,21566664843]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r187,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r184,lp2d3e4b6751r160,lp2d3e4b6751r167,lp2d3e4b6751r250,lp2d3e4b6751r194,lp2d3e4b6751r89,lp2d3e4b6751r195,lp2d3e4b6751r249],[10,9917405080,150000050000,20697814658,16210511508,1615283350,1615283350,1000,7033329420,12660043960,69501875162,70056147864,85953140124,30251466964,21566664843,8497130960,9901798460,762877310,21566664843]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r77,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r187,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r184,lp2d3e4b6751r160,lp2d3e4b6751r167,lp2d3e4b6751r251,lp2d3e4b6751r194,lp2d3e4b6751r197,lp2d3e4b6751r198,lp2d3e4b6751r249],[10,9917405080,150000050000,20697814658,16210511508,1615283350,1615283350,1000,7033329420,12660043960,69501875162,70056147864,85953140124,30251466964,21566664843,8497130960,9901798460,762877310,21566664843]⟩,⟨[lp2d3e4b6751r155,lp2d3e4b6751r105,lp2d3e4b6751r20,lp2d3e4b6751r187,lp2d3e4b6751r11,lp2d3e4b6751r93,lp2d3e4b6751r87,lp2d3e4b6751r79,lp2d3e4b6751r80,lp2d3e4b6751r82,lp2d3e4b6751r184,lp2d3e4b6751r159,lp2d3e4b6751r167,lp2d3e4b6751r189,lp2d3e4b6751r252,lp2d3e4b6751r253,lp2d3e4b6751r201,lp2d3e4b6751r254,lp2d3e4b6751r249],[10,150000050000,20697814658,16210511508,1615283350,1615283350,1000,7033329420,12660043960,69501875162,70056147864,9917405080,30251466964,646651127,8497130960,9255147333,95870545204,762877310,21566664843]⟩]
private theorem lp2d3e4b6751k14:FQ.allOk 18 lp2d3e4b6751c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x361:Rules53 .f 512 ⟨11629806560,11629806560,-19752314912,323056670,14676959330,-15000000000,-610302487,0,991740508,30000005000,703332942,1266004396,-8658017862,100,849713096,990179846,76287731⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d3e4b6751k7 0 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 re un ezr erz kwz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp2d3e4b6751k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp2d3e4b6751k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz t0 y0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp2d3e4b6751k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz av ezr erz az t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez t0 y0 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw t0 y0 d1x2 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.floor ut ez erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr t0 y0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ezr erz t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez ezr t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.pay.pole.1 un ezr t0 y0 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr erz t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ez ezr hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d3e4b6751k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp2d3e4b6751k4 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d3e4b6751k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos ut ez kwz y0 d0x0 d3x0 d4x0
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exact False.elim (FQ.f1 lp2d3e4b6751k0 1 d0x0 d5x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (128) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d3e4b6751k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hK h.cz h.pay.pos ut tf y0 d0x0 d1x0 d2x0 d3x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos ut ay ez y0 d0x0 d3x0 d4x0 d5x1 d6x0 d7x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d3e4b6751k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz h.pay.pos ut y0 d0x0 d2x0 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d3e4b6751k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez tf y0 d0x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.floor ut ez tf y0 d0x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz ut ez tf y0 d0x0 d3x0 d5x1 d5x2 d5x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.floor ut ez tf y0 d0x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz ut ez tf y0 d0x0 d5x1 d5x2 d5x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz ut ez tf y0 d0x0 d5x1 d5x2 d5x3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d3e4b6751k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos h.pay.pole.1 tf y0 d1x0 d3x0 d3x3 d3x5 ve
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exact False.elim (FQ.f5 lp2d3e4b6751k3 0 h.q.he.2 h.q.hv.1 tf d1x1 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d3e4b6751k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz h.pay.pos ut ez kwz y0 d0x0 d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d3e4b6751k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d2x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
       ·exact False.elim (FQ.f5 lp2d3e4b6751k3 1 tf d1x1 d3x0 ve d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d3e4b6751k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos h.pay.pole.1 kz y0 d1x1 d3x0 d3x5 ve d4x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp2d3e4b6751k0 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp2d3e4b6751k4 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp2d3e4b6751k1 0 d0x0 d2x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d3e4b6751k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos kwz y0 d0x1 d2x0 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp2d3e4b6751k4 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases step53 T (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos uk tf y0 d0x1 d1x1 d2x0 d2x2 d4x0
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases splitGap53 h.modT (by decide) (2) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lp2d3e4b6751k1 1 um d4x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d3e4b6751k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos um uk y0 d0x1 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos um kwz y0 d0x1 d1x1 d2x2 d3x0 d5x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 1 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.pos h.pay.floor um ut av uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k11 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut uv cm hg ie ef gr hw z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2d3e4b6751k14 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2d3e4b6751k14 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2d3e4b6751k14 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k11 7 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pos ut uk ur ie hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2d3e4b6751k14 3 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs hX lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 6 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie hs lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp2d3e4b6751k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 7 ζ h.q.he.1 h.q.hi h.cz h.pay.pos ut uk ur ie hs rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 8 ζ h.q.he.1 h.q.hi h.cz h.pay.pos ut uk ur ie hs rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 9 ζ h.q.he.1 h.q.hi h.cz h.pay.pos ut uk ur ie hs rv xmu y d0x0 d1x0 d2x0 d2x1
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
   ·exact False.elim (FQ.f8 lp2d3e4b6751k5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp2d3e4b6751k5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 10 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 12 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·exact False.elim (FQ.f9 lp2d3e4b6751k6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (FQ.f9 lp2d3e4b6751k6 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k11 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·rcases step53 w (666) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d3e4b6751k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d1x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lp2d3e4b6751k4 1 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 13 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d2x1 d3x0
     ·rcases step53 k (333) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp2d3e4b6751k6 2 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x2 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 14 ζ h.q.hc h.q.hL h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2 d2x0 d3x0
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f1 lp2d3e4b6751k0 0 d1x1 d3x0)
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exact False.elim (FQ.f1 lp2d3e4b6751k0 0 d1x1 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k12 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos um high.eq g0x0 wax0 wax1 wax2 d1x2 d2x0 d3x1 d4x1
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp2d3e4b6751k0 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 0 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
     ·rcases step53 p (1653) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp2d3e4b6751k6 3 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 1 ζ h.q.hc h.q.hX h.q.ha h.cz ut hg ie lm high.eq high.w2 wax0 wax1 wax2 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 3 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact False.elim (FQ.f6 lp2d3e4b6751k4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 11 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 12 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 13 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d3e4b6751k13 14 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x361

section ProofsLocalPay72PriceProofF12863x312
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp154d61bc7er0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp154d61bc7er1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp154d61bc7er2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lp154d61bc7er3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lp154d61bc7er4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp154d61bc7er5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp154d61bc7er6:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def lp154d61bc7er7:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def lp154d61bc7er8:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp154d61bc7er9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp154d61bc7er10:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def lp154d61bc7er11:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 3))
private noncomputable def lp154d61bc7er12:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp154d61bc7er13:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp154d61bc7er14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp154d61bc7er15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp154d61bc7er16:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp154d61bc7er17:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp154d61bc7er18:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp154d61bc7er19:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 256))
private noncomputable def lp154d61bc7er20:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 31))
private noncomputable def lp154d61bc7er21:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp154d61bc7er22:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp154d61bc7er23:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp154d61bc7er24:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp154d61bc7er25:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp154d61bc7er26:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp154d61bc7er27:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp154d61bc7er28:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lp154d61bc7er29:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lp154d61bc7er30:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lp154d61bc7er31:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lp154d61bc7er32:FQ.R:=.le (.v 4) (.k 170)
private noncomputable def lp154d61bc7er33:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lp154d61bc7er34:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lp154d61bc7er35:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lp154d61bc7er36:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lp154d61bc7er37:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp154d61bc7er38:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp154d61bc7er39:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp154d61bc7er40:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp154d61bc7er41:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp154d61bc7er42:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp154d61bc7er43:FQ.R:=.le (.k 256) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp154d61bc7er44:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp154d61bc7er45:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp154d61bc7er46:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lp154d61bc7er47:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp154d61bc7er48:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp154d61bc7er49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lp154d61bc7er50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lp154d61bc7er51:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lp154d61bc7er52:FQ.R:=.le (.v 4) (.k 165)
private noncomputable def lp154d61bc7er53:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp154d61bc7er54:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lp154d61bc7er55:FQ.R:=.eq (.v 2) (.k 256)
private noncomputable def lp154d61bc7er56:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def lp154d61bc7er57:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def lp154d61bc7er58:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp154d61bc7er59:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def lp154d61bc7er60:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp154d61bc7er61:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lp154d61bc7er62:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def lp154d61bc7er63:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp154d61bc7er64:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp154d61bc7er65:FQ.R:=.le (.v 8) (.k 798)
private noncomputable def lp154d61bc7er66:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (21586897184) (.sub (.v 0) (.v 1))) (.mul (20617964392) (.v 1))) (.mul (-23059128424) (.v 2))) (.mul (4599657606) (.v 3))) (.mul (14213837595) (.sub (.v 4) (.v 5)))) (.mul (-18813479202) (.v 6))) (.mul (-1514446775) (.sub (.v 7) (.v 5)))) (.mul (3223371620) (.v 8))) (.mul (419065113) (.v 9))) (.mul (1186131360) (.v 10))) (.mul (100) (.v 11))) (.mul (734558591) (.v 12))) (.mul (368267246) (.v 13))) (.mul (189305847) (.v 14))) (.k 0)
private noncomputable def lp154d61bc7er67:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp154d61bc7er68:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp154d61bc7er69:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp154d61bc7er70:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp154d61bc7er71:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp154d61bc7er72:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp154d61bc7er73:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp154d61bc7er74:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp154d61bc7er75:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp154d61bc7er76:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp154d61bc7er77:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp154d61bc7er78:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp154d61bc7er79:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp154d61bc7er80:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp154d61bc7er81:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lp154d61bc7er82:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def lp154d61bc7er83:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp154d61bc7er84:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp154d61bc7er85:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp154d61bc7er86:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp154d61bc7er87:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp154d61bc7er88:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp154d61bc7er89:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp154d61bc7er90:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.neg (.k 2)))
private noncomputable def lp154d61bc7er91:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp154d61bc7er92:FQ.R:=.le (.mul (256) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp154d61bc7er93:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp154d61bc7er94:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp154d61bc7er95:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lp154d61bc7er96:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp154d61bc7er97:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp154d61bc7er98:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp154d61bc7er99:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp154d61bc7er100:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp154d61bc7er101:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp154d61bc7er102:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def lp154d61bc7er103:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp154d61bc7er104:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp154d61bc7er105:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp154d61bc7er106:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp154d61bc7er107:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp154d61bc7er108:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp154d61bc7er109:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp154d61bc7er110:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp154d61bc7er111:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp154d61bc7er112:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp154d61bc7er113:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp154d61bc7er114:FQ.R:=.le (.k 256) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp154d61bc7er115:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp154d61bc7er116:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp154d61bc7er117:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp154d61bc7er118:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp154d61bc7er119:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp154d61bc7er120:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp154d61bc7er121:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp154d61bc7er122:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp154d61bc7er123:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp154d61bc7er124:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp154d61bc7er125:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp154d61bc7er126:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp154d61bc7er127:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp154d61bc7er128:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp154d61bc7er129:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp154d61bc7er130:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp154d61bc7er131:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp154d61bc7er132:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp154d61bc7er133:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp154d61bc7er134:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp154d61bc7er135:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp154d61bc7er136:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp154d61bc7er137:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp154d61bc7er138:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp154d61bc7er139:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lp154d61bc7er140:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp154d61bc7er141:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp154d61bc7er142:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp154d61bc7er143:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp154d61bc7er144:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp154d61bc7er145:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp154d61bc7er146:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp154d61bc7er147:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lp154d61bc7er148:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp154d61bc7er149:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 3))
private noncomputable def lp154d61bc7er150:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (21586897184) (.sub (.v 0) (.v 1))) (.mul (20617964392) (.v 1))) (.mul (-23059128424) (.v 2))) (.mul (4599657606) (.v 3))) (.mul (14213837595) (.sub (.v 4) (.v 5)))) (.mul (-18813479202) (.v 6))) (.mul (-1514446775) (.sub (.v 7) (.v 5)))) (.mul (3223371620) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (419065113) (.v 9))) (.mul (1186131360) (.v 10))) (.mul (-9722205507) (.v 11))) (.mul (100) (.v 12))) (.mul (734558591) (.v 13))) (.mul (368267246) (.v 14))) (.mul (189305847) (.v 15))) (.k 0)
private noncomputable def lp154d61bc7er151:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lp154d61bc7er152:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lp154d61bc7er153:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp154d61bc7er154:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lp154d61bc7er155:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lp154d61bc7er156:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp154d61bc7er157:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 15)
private noncomputable def lp154d61bc7er158:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp154d61bc7er159:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp154d61bc7er160:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp154d61bc7er161:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp154d61bc7er162:FQ.R:=.le (.mul (-15) (.k 256)) (.v 15)
private noncomputable def lp154d61bc7er163:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp154d61bc7er164:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lp154d61bc7er165:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lp154d61bc7er166:FQ.R:=.le (.mul (3) (.k 256)) (.v 14)
private noncomputable def lp154d61bc7er167:FQ.R:=.le (.mul (30) (.k 256)) (.v 15)
private noncomputable def lp154d61bc7er168:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lp154d61bc7er169:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def lp154d61bc7er170:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp154d61bc7er171:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp154d61bc7er172:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lp154d61bc7er173:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp154d61bc7er174:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp154d61bc7er175:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp154d61bc7er176:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp154d61bc7er177:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def lp154d61bc7er178:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lp154d61bc7er179:FQ.R:=.le (.mul (-10) (.k 256)) (.v 15)
private noncomputable def lp154d61bc7er180:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp154d61bc7er181:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lp154d61bc7er182:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lp154d61bc7er183:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def lp154d61bc7er184:FQ.R:=.le (.v 16) (.mul (3) (.k 256))
private noncomputable def lp154d61bc7er185:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def lp154d61bc7er186:FQ.R:=.le (.mul (6) (.k 256)) (.v 15)
private noncomputable def lp154d61bc7er187:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lp154d61bc7er188:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lp154d61bc7er189:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lp154d61bc7er190:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp154d61bc7er191:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lp154d61bc7er192:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp154d61bc7er193:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp154d61bc7er194:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp154d61bc7er195:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lp154d61bc7er196:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp154d61bc7er197:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lp154d61bc7er198:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp154d61bc7er199:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp154d61bc7er200:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp154d61bc7er201:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lp154d61bc7er202:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def lp154d61bc7er203:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lp154d61bc7er204:FQ.R:=.le (.mul (-13) (.k 256)) (.v 15)
private noncomputable def lp154d61bc7er205:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lp154d61bc7er206:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 89))
private noncomputable def lp154d61bc7er207:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lp154d61bc7er208:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp154d61bc7er209:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp154d61bc7er210:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp154d61bc7er211:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp154d61bc7er212:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp154d61bc7er213:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp154d61bc7er214:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp154d61bc7er215:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lp154d61bc7er216:FQ.R:=.le (.mul (-12) (.k 256)) (.v 15)
private noncomputable def lp154d61bc7er217:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp154d61bc7er218:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp154d61bc7er219:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def lp154d61bc7er220:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lp154d61bc7er221:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lp154d61bc7er222:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def lp154d61bc7er223:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp154d61bc7er224:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lp154d61bc7er225:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp154d61bc7er226:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp154d61bc7er227:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp154d61bc7er228:FQ.R:=.le (.v 9) (.k 829)
private noncomputable def lp154d61bc7er229:FQ.R:=.le (.add (.k 829) (.k 1)) (.v 9)
private noncomputable def lp154d61bc7er230:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp154d61bc7er231:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp154d61bc7er232:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp154d61bc7er233:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp154d61bc7er234:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp154d61bc7er235:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp154d61bc7er236:FQ.R:=.le (.mul (-9) (.k 256)) (.v 15)
private noncomputable def lp154d61bc7er237:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp154d61bc7er238:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lp154d61bc7er239:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def lp154d61bc7er240:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lp154d61bc7er241:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def lp154d61bc7er242:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp154d61bc7er243:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def lp154d61bc7er244:FQ.R:=.le (.v 17) (.mul (3) (.k 256))
private noncomputable def lp154d61bc7er245:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp154d61bc7er246:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def lp154d61bc7er247:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lp154d61bc7er248:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp154d61bc7ec0:List FQ.C:=[⟨[lp154d61bc7er0,lp154d61bc7er1],[1,1]⟩,⟨[lp154d61bc7er1,lp154d61bc7er0],[1,1]⟩,⟨[lp154d61bc7er2,lp154d61bc7er3],[1,1]⟩]
private theorem lp154d61bc7ek0:FQ.allOk 1 lp154d61bc7ec0=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec1:List FQ.C:=[⟨[lp154d61bc7er0,lp154d61bc7er4,lp154d61bc7er5],[1,2,1]⟩,⟨[lp154d61bc7er6,lp154d61bc7er7,lp154d61bc7er8],[2,1,1]⟩,⟨[lp154d61bc7er9,lp154d61bc7er10,lp154d61bc7er11],[2,1,1]⟩,⟨[lp154d61bc7er12,lp154d61bc7er0,lp154d61bc7er13],[1,1,1]⟩]
private theorem lp154d61bc7ek1:FQ.allOk 2 lp154d61bc7ec1=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec2:List FQ.C:=[⟨[lp154d61bc7er14,lp154d61bc7er15],[1,1]⟩]
private theorem lp154d61bc7ek2:FQ.allOk 3 lp154d61bc7ec2=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec3:List FQ.C:=[⟨[lp154d61bc7er16,lp154d61bc7er17,lp154d61bc7er18,lp154d61bc7er19,lp154d61bc7er20],[4,4,4,1,4]⟩,⟨[lp154d61bc7er9,lp154d61bc7er21,lp154d61bc7er22,lp154d61bc7er23,lp154d61bc7er24,lp154d61bc7er25],[2,1,1,1,-3,1]⟩]
private theorem lp154d61bc7ek3:FQ.allOk 6 lp154d61bc7ec3=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec4:List FQ.C:=[⟨[lp154d61bc7er16,lp154d61bc7er26,lp154d61bc7er27,lp154d61bc7er28,lp154d61bc7er29,lp154d61bc7er30,lp154d61bc7er31,lp154d61bc7er32],[3,3,5,6,1,-1,1,9]⟩,⟨[lp154d61bc7er9,lp154d61bc7er33,lp154d61bc7er28,lp154d61bc7er34,lp154d61bc7er35,lp154d61bc7er36,lp154d61bc7er37,lp154d61bc7er25],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem lp154d61bc7ek4:FQ.allOk 7 lp154d61bc7ec4=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec5:List FQ.C:=[⟨[lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er38,lp154d61bc7er39,lp154d61bc7er40,lp154d61bc7er41,lp154d61bc7er42,lp154d61bc7er43,lp154d61bc7er44],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp154d61bc7er16,lp154d61bc7er26,lp154d61bc7er27,lp154d61bc7er39,lp154d61bc7er45,lp154d61bc7er46,lp154d61bc7er47,lp154d61bc7er48,lp154d61bc7er49],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp154d61bc7er16,lp154d61bc7er26,lp154d61bc7er27,lp154d61bc7er39,lp154d61bc7er45,lp154d61bc7er46,lp154d61bc7er47,lp154d61bc7er48,lp154d61bc7er50],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp154d61bc7er16,lp154d61bc7er26,lp154d61bc7er27,lp154d61bc7er39,lp154d61bc7er45,lp154d61bc7er46,lp154d61bc7er48,lp154d61bc7er51,lp154d61bc7er52],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[lp154d61bc7er9,lp154d61bc7er53,lp154d61bc7er54,lp154d61bc7er55,lp154d61bc7er56,lp154d61bc7er57,lp154d61bc7er58,lp154d61bc7er59],[14,4,12,8,-3,6,6,12]⟩]
private theorem lp154d61bc7ek5:FQ.allOk 8 lp154d61bc7ec5=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec6:List FQ.C:=[⟨[lp154d61bc7er9,lp154d61bc7er21,lp154d61bc7er38,lp154d61bc7er60,lp154d61bc7er61,lp154d61bc7er62,lp154d61bc7er63,lp154d61bc7er64,lp154d61bc7er36,lp154d61bc7er65],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lp154d61bc7ek6:FQ.allOk 9 lp154d61bc7ec6=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec7:List FQ.C:=[⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er16,lp154d61bc7er68,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er73,lp154d61bc7er74,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er77,lp154d61bc7er78,lp154d61bc7er79,lp154d61bc7er80],[5,16116858100,36099725105,15999,4844663960,500,2095325565,5930656800,27077411148,36419574950,27077395149,30570425911,-22998224034,3672792955,1841336230,946529235]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er83,lp154d61bc7er16,lp154d61bc7er84,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er71,lp154d61bc7er85,lp154d61bc7er86,lp154d61bc7er87,lp154d61bc7er88,lp154d61bc7er89,lp154d61bc7er90],[4,12893486480,2938234364,1473068984,75253916808,7217876764,24456417524,3875731168,400,1676260452,25398781640,50797563280,757223388,92236513696,20654256200,5884380327]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er16,lp154d61bc7er84,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er71,lp154d61bc7er85,lp154d61bc7er87,lp154d61bc7er88,lp154d61bc7er89,lp154d61bc7er91,lp154d61bc7er92,lp154d61bc7er58],[4,12893486480,2938234364,1473068984,82471793572,63996,3875731168,400,1676260452,25398781640,757223388,92236513696,20654256200,75253916808,12929098875,24456353528]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er83,lp154d61bc7er27,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er70,lp154d61bc7er71,lp154d61bc7er85,lp154d61bc7er94,lp154d61bc7er95,lp154d61bc7er87,lp154d61bc7er89,lp154d61bc7er96],[4,12893486480,2938234364,1473068984,48720534338,84804830382,33751259234,37626990402,400,1676260452,25398781640,26533382470,5884380327,757223388,20654256200,88424553682]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er83,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er70,lp154d61bc7er71,lp154d61bc7er86,lp154d61bc7er87,lp154d61bc7er88,lp154d61bc7er97,lp154d61bc7er98,lp154d61bc7er90],[12,38680459440,8814703092,4419206952,225761750424,8824406272,12829224020,24456417524,1200,5028781356,176849107364,2271670164,178883870992,123925537200,14233576320,17653140981]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er83,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er70,lp154d61bc7er71,lp154d61bc7er87,lp154d61bc7er88,lp154d61bc7er97,lp154d61bc7er91,lp154d61bc7er98,lp154d61bc7er92],[3,9670114860,2203675773,1104801738,12228160765,46418378409,3207306005,6114104381,300,1257195339,567917541,44720967748,30981384300,44212276841,3558394080,6639783965]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er83,lp154d61bc7er16,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er71,lp154d61bc7er99,lp154d61bc7er95,lp154d61bc7er87,lp154d61bc7er88,lp154d61bc7er100,lp154d61bc7er101,lp154d61bc7er102],[4,12893486480,2938234364,1473068984,75253916808,7217876764,3875731168,400,1676260452,75253980804,5884380327,757223388,92236513696,24456417524,50797563280,4744525440]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er83,lp154d61bc7er16,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er71,lp154d61bc7er103,lp154d61bc7er99,lp154d61bc7er86,lp154d61bc7er87,lp154d61bc7er88,lp154d61bc7er91,lp154d61bc7er104],[1,3223371620,734558591,368267246,12929098875,7688849518,968932792,100,419065113,4213023719,6114104381,6815010493,189305847,23059128424,5884380327,1186131360]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er16,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er95,lp154d61bc7er87,lp154d61bc7er37,lp154d61bc7er105,lp154d61bc7er97,lp154d61bc7er106,lp154d61bc7er101],[4,12893486480,2938234364,1473068984,82471857568,3875731168,400,1676260452,4744525440,5884380327,757223388,92236513696,37626990402,50797563280,75253916808,88424553682]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er16,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er107,lp154d61bc7er95,lp154d61bc7er87,lp154d61bc7er37,lp154d61bc7er97,lp154d61bc7er106,lp154d61bc7er108],[4,12893486480,2938234364,1473068984,58015440044,3875731168,400,1676260452,4744525440,24456417524,5884380327,757223388,-7473884632,50797563280,75253916808,50797563280]⟩]
private theorem lp154d61bc7ek7:FQ.allOk 15 lp154d61bc7ec7=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec8:List FQ.C:=[⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er110,lp154d61bc7er111,lp154d61bc7er74,lp154d61bc7er76,lp154d61bc7er112,lp154d61bc7er113,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er116],[2,6446743240,1469117182,736534492,16238498212,7624839364,1937865584,200,245064546,8114968456,3238187928,31178377530,3210392946,13153760692,5313109449,378611694,593065680]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er111,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er112,lp154d61bc7er113,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er117,lp154d61bc7er116],[2,6446743240,1469117182,736534492,22388121340,7283416960,1937865584,200,9392640016,341422404,33911766690,4190651130,10420371532,5639862177,378611694,81688182,593065680]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er83,lp154d61bc7er16,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er72,lp154d61bc7er73,lp154d61bc7er94,lp154d61bc7er75,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er117,lp154d61bc7er119],[4,12893486480,2938234364,1473068984,14258594452,5074055428,3875731168,400,49600324304,4744525440,17272354240,24166596176,34034958760,17867588595,757223388,558753484,57981626564]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er121,lp154d61bc7er122],[2,6446743240,1469117182,736534492,1840482703,3025683016,20244671976,17017479380,1937865584,200,12699390820,37372115542,3082974687,378611694,10327128100,419065113,4190651130]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er124],[2,6446743240,1469117182,736534492,20698412788,21409640090,1164968114,8636177120,1937865584,200,4190651130,12699390820,37372115542,3082974687,378611694,10327128100,419065113]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er125,lp154d61bc7er126],[20,64467432400,14691171820,7365344920,39917531800,114070172740,19378655840,2000,53556192440,59239606000,67754302200,182795747940,30829746870,3786116940,35516978800,582484057,3608167073]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er127,lp154d61bc7er128],[2,6446743240,1469117182,736534492,8126459398,4647035570,1164968114,10731502685,1937865584,200,12699390820,24800162152,3082974687,378611694,10327128100,6285976695,419065113]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er123,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er72,lp154d61bc7er73,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er129],[4,12893486480,2938234364,1473068984,27937738196,60601384140,2329936228,3875731168,400,5587534840,4744525440,17272354240,34034958760,41219022044,6165949374,757223388,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er123,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er72,lp154d61bc7er73,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er130],[8,25786972960,5876468728,2946137968,67050546072,143552907640,4659872456,7751462336,800,5587534840,9489050880,34544708480,68069917520,93613113768,12331898748,1514446776,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er113,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er131,lp154d61bc7er122],[2,6446743240,1469117182,736534492,10576076800,3025683016,17017479380,1937865584,200,12699390820,27249779554,10122335988,3082974687,378611694,10327128100,419065113,4190651130]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er113,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er124],[2,6446743240,1469117182,736534492,9993592743,1164968114,8636177120,1937865584,200,4190651130,12699390820,26667295497,10704820045,3082974687,378611694,10327128100,419065113]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er132,lp154d61bc7er125,lp154d61bc7er126],[20,64467432400,14691171820,7365344920,134028938640,19378655840,2000,53556192440,79198371900,47795536300,182795747940,30829746870,3786116940,55475744700,19958765900,582484057,3608167073]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er127,lp154d61bc7er133,lp154d61bc7er128],[20,64467432400,14691171820,7365344920,43403130275,11521312280,136439229700,19378655840,2000,126993908200,236351940380,30829746870,3786116940,103271281000,45385245240,582484057,3608167073]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er132,lp154d61bc7er129],[4,12893486480,2938234364,1473068984,2329936228,30300692070,3875731168,400,5587534840,21664514950,3734266690,41219022044,6165949374,757223388,16919989510,2362953874,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er27,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er132,lp154d61bc7er130],[8,25786972960,5876468728,2946137968,7413072600,4659872456,68069917520,7751462336,800,5587534840,50797563280,93613113768,12331898748,1514446776,41308512400,1019371448,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er16,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er132,lp154d61bc7er134,lp154d61bc7er122],[2,6446743240,1469117182,736534492,3025683016,22949164238,1937865584,200,10249773418,2449617402,20609511022,3082974687,378611694,7877510698,1995876590,419065113,4190651130]⟩]
private theorem lp154d61bc7ek8:FQ.allOk 16 lp154d61bc7ec8=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec9:List FQ.C:=[⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er132,lp154d61bc7er126],[2,6446743240,1469117182,736534492,1164968114,15150346035,1937865584,200,4190651130,10832257475,1867133345,20609511022,3082974687,378611694,8459994755,2578360647,419065113]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er16,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er135,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er133,lp154d61bc7er132,lp154d61bc7er136],[220,709141756400,161602890020,81018794120,136855739600,1989947919820,213165214240,22000,1176467424020,146977044120,2463015604580,339127215570,41647286340,915518524820,20598963813,298045069945,25498198617]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er132,lp154d61bc7er137],[4,12893486480,2938234364,1473068984,2329936228,30300692070,3875731168,400,5587534840,21664514950,3734266690,41219022044,6165949374,757223388,16919989510,2362953874,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er27,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er132,lp154d61bc7er138],[8,25786972960,5876468728,2946137968,7413072600,4659872456,68069917520,7751462336,800,5587534840,50797563280,93613113768,12331898748,1514446776,41308512400,1019371448,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er139,lp154d61bc7er131],[2,6446743240,1469117182,736534492,20698412788,3025683016,20244671976,8636177120,1937865584,200,12699390820,37372115542,3082974687,378611694,10327128100,4190651130,419065113]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er16,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er139,lp154d61bc7er134],[2,6446743240,1469117182,736534492,3025683016,3991753180,12571985388,1937865584,200,8253896828,4445493992,20609511022,3082974687,378611694,5881634108,4190651130,419065113]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er140,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er127,lp154d61bc7er133,lp154d61bc7er136],[90,290103445800,66110273190,33144052140,51845905260,700782794200,86806260550,87203951280,9000,571472586900,1063583731710,138733860915,17037526230,464720764500,30621082480,6961491284,11896438801]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er16,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er139,lp154d61bc7er137],[4,12893486480,2938234364,1473068984,3257598612,2395971520,27937738196,3875731168,400,19301561076,6097220564,41219022044,6165949374,757223388,14557035636,5587534840,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er141,lp154d61bc7er85,lp154d61bc7er74,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er139,lp154d61bc7er138],[8,25786972960,5876468728,2946137968,2753200144,67050546072,7751462336,800,91709064,50333732088,927662384,93613113768,12331898748,1514446776,40844681208,5587534840,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er141,lp154d61bc7er85,lp154d61bc7er94,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er127,lp154d61bc7er142],[2,6446743240,1469117182,736534492,4647035570,1165000112,1937865584,200,9566502573,12699390820,1164968114,24800162152,3082974687,378611694,10327128100,6285976695,419065113]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er131,lp154d61bc7er122],[2,6446743240,1469117182,736534492,20698412788,3025683016,20244671976,17017479380,1937865584,200,12699390820,37372115542,3082974687,378611694,10327128100,419065113,4190651130]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er94,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er124],[2,6446743240,1469117182,736534492,21863380902,21409640090,8636177120,1937865584,200,4190651130,12699390820,1164968114,37372115542,3082974687,378611694,10327128100,419065113]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er141,lp154d61bc7er85,lp154d61bc7er94,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er126],[2,6446743240,1469117182,736534492,13736953502,1937865584,200,4190651130,1413392533,10832257475,1164968114,1867133345,20609511022,3082974687,378611694,8459994755,419065113]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er94,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er143,lp154d61bc7er128],[22,70914175640,16160289002,8101879412,20488005597,13401531100,187192273180,21316521424,2200,139693299020,242695864,260229830282,33912721557,4164728634,113598409100,1257195339,3352520904]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er27,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er129],[4,12893486480,2938234364,1473068984,4725907748,2329936228,27937738196,3875731168,400,5587534840,19301561076,6097220564,41219022044,6165949374,757223388,14557035636,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er27,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er130],[8,25786972960,5876468728,2946137968,9451815496,4659872456,67050546072,7751462336,800,5587534840,49778191832,1019371448,93613113768,12331898748,1514446776,40289140952,139688371]⟩]
private theorem lp154d61bc7ek9:FQ.allOk 16 lp154d61bc7ec9=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec10:List FQ.C:=[⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er16,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er134,lp154d61bc7er122],[2,6446743240,1469117182,736534492,3025683016,3991753180,20953287648,1937865584,200,8253896828,4445493992,20609511022,3082974687,378611694,5881634108,419065113,4190651130]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er94,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er126],[2,6446743240,1469117182,736534492,2826785066,13736953502,1937865584,200,4190651130,9418864942,1164968114,3280525878,20609511022,3082974687,378611694,7046602222,419065113]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er143,lp154d61bc7er128],[22,70914175640,16160289002,8101879412,20245309733,13401531100,242695864,187192273180,21316521424,2200,139693299020,260229830282,33912721557,4164728634,113598409100,1257195339,3352520904]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er94,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er129],[4,12893486480,2938234364,1473068984,66035292,30267674424,3875731168,400,5587534840,21631497304,2329936228,3767284336,41219022044,6165949374,757223388,16886971864,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er94,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er130],[8,25786972960,5876468728,2946137968,3640501008,7413072600,68069917520,7751462336,800,5587534840,50797563280,4659872456,93613113768,12331898748,1514446776,41308512400,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er143,lp154d61bc7er136],[22,70914175640,16160289002,8101879412,20245309733,13401531100,242695864,187192273180,21316521424,2200,139693299020,260229830282,33912721557,4164728634,113598409100,1257195339,3352520904]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er27,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er137],[4,12893486480,2938234364,1473068984,4725907748,2329936228,27937738196,3875731168,400,5587534840,19301561076,6097220564,41219022044,6165949374,757223388,14557035636,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er94,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er138],[8,25786972960,5876468728,2946137968,3640501008,7413072600,68069917520,7751462336,800,5587534840,50797563280,4659872456,93613113768,12331898748,1514446776,41308512400,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er72,lp154d61bc7er73,lp154d61bc7er94,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er113,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er144,lp154d61bc7er128],[20,64467432400,14691171820,7365344920,13105307015,19378655840,2000,23722627200,86361771200,11649681140,170174793800,54591649870,193409971650,30829746870,3786116940,1257195339,2933455791]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er141,lp154d61bc7er85,lp154d61bc7er94,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er129],[4,12893486480,2938234364,1473068984,30267674424,3875731168,400,5587534840,33017646,21664514950,2329936228,3734266690,41219022044,6165949374,757223388,16919989510,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er72,lp154d61bc7er73,lp154d61bc7er94,lp154d61bc7er75,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er130],[8,25786972960,5876468728,2946137968,71710418528,143552907640,7751462336,800,5587534840,9489050880,34544708480,4659872456,68069917520,93613113768,12331898748,1514446776,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er144,lp154d61bc7er128],[20,64467432400,14691171820,7365344920,24690803725,46470355700,11649681140,170174793800,19378655840,2000,126993908200,248001621520,30829746870,3786116940,103271281000,1257195339,2933455791]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er144,lp154d61bc7er136],[20,64467432400,14691171820,7365344920,24690803725,46470355700,11649681140,170174793800,19378655840,2000,126993908200,248001621520,30829746870,3786116940,103271281000,1257195339,2933455791]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er27,lp154d61bc7er123,lp154d61bc7er109,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er118,lp154d61bc7er85,lp154d61bc7er94,lp154d61bc7er76,lp154d61bc7er114,lp154d61bc7er115,lp154d61bc7er89,lp154d61bc7er138],[8,25786972960,5876468728,2946137968,7413072600,3640501008,68069917520,7751462336,800,5587534840,50797563280,1019371448,93613113768,12331898748,1514446776,41308512400,139688371]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er83,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er70,lp154d61bc7er110,lp154d61bc7er85,lp154d61bc7er94,lp154d61bc7er95,lp154d61bc7er87,lp154d61bc7er88,lp154d61bc7er89,lp154d61bc7er145,lp154d61bc7er127],[12,38680459440,8814703092,4419206952,195197665752,31268088992,42895282496,1200,5028781356,76196344920,25535303316,63960743387,2271670164,79593107788,61962768600,365432037892,185230409624]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er83,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er95,lp154d61bc7er87,lp154d61bc7er88,lp154d61bc7er89,lp154d61bc7er145,lp154d61bc7er127,lp154d61bc7er133],[12,38680459440,8814703092,4419206952,213189797034,54925198380,21210526280,32837719784,1200,76196344920,63960743387,2271670164,145358661952,61962768600,445892539588,185230409624,2514390678]⟩]
private theorem lp154d61bc7ek10:FQ.allOk 16 lp154d61bc7ec10=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec11:List FQ.C:=[⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er83,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er95,lp154d61bc7er87,lp154d61bc7er88,lp154d61bc7er89,lp154d61bc7er145,lp154d61bc7er127,lp154d61bc7er143],[6,19340229720,4407351546,2209603476,106594898517,14890645800,14795914270,20609511022,600,38098172460,39314011171,1135835082,55916726456,30981384300,243899525444,71661949162,1257195339]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er83,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er70,lp154d61bc7er85,lp154d61bc7er95,lp154d61bc7er87,lp154d61bc7er88,lp154d61bc7er89,lp154d61bc7er145,lp154d61bc7er127,lp154d61bc7er144],[12,38680459440,8814703092,4419206952,213189797034,4637384820,37973130800,49600324304,1200,76196344920,80723347907,2271670164,78308243872,61962768600,479417748628,151705200584,2514390678]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er83,lp154d61bc7er16,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er99,lp154d61bc7er95,lp154d61bc7er87,lp154d61bc7er88,lp154d61bc7er116,lp154d61bc7er100,lp154d61bc7er146,lp154d61bc7er101,lp154d61bc7er147],[4,12893486480,2938234364,1473068984,66872614548,20627960380,3875731168,400,142304398884,5884380327,757223388,92236513696,1676260452,108269440124,8381302260,17272354240,1960516368]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er83,lp154d61bc7er16,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er103,lp154d61bc7er86,lp154d61bc7er87,lp154d61bc7er88,lp154d61bc7er116,lp154d61bc7er146,lp154d61bc7er148,lp154d61bc7er149,lp154d61bc7er90],[4,12893486480,2938234364,1473068984,66872614548,20627960380,3875731168,400,37955991496,142304398884,757223388,92236513696,1676260452,8381302260,125032044644,1960516368,5884380327]⟩,⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er16,lp154d61bc7er69,lp154d61bc7er70,lp154d61bc7er103,lp154d61bc7er86,lp154d61bc7er87,lp154d61bc7er88,lp154d61bc7er116,lp154d61bc7er146,lp154d61bc7er91,lp154d61bc7er148,lp154d61bc7er149,lp154d61bc7er92],[2,6446743240,1469117182,736534492,43750287464,1937865584,200,18977995748,37715892168,378611694,46118256848,838130226,4190651130,33436307274,62516022322,980258184,5416886655]⟩,⟨[lp154d61bc7er150,lp154d61bc7er151,lp154d61bc7er152,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er85,lp154d61bc7er153,lp154d61bc7er154,lp154d61bc7er155,lp154d61bc7er156,lp154d61bc7er95,lp154d61bc7er157,lp154d61bc7er89,lp154d61bc7er158],[6,4407351546,2209603476,71531357924,6414612010,12228208762,600,2514390678,26936782106,22322780708,19340229720,137856104042,67119154788,30932708911,1135835082,19819993946,88424553682]⟩,⟨[lp154d61bc7er150,lp154d61bc7er151,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er103,lp154d61bc7er154,lp154d61bc7er155,lp154d61bc7er95,lp154d61bc7er157,lp154d61bc7er159,lp154d61bc7er88,lp154d61bc7er158],[6,4407351546,2209603476,67119154788,4412203136,6414612010,12228208762,600,2514390678,76196344920,19340229720,137856104042,30932708911,1135835082,7116788160,89441935496,88424553682]⟩,⟨[lp154d61bc7er150,lp154d61bc7er151,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er85,lp154d61bc7er153,lp154d61bc7er154,lp154d61bc7er155,lp154d61bc7er156,lp154d61bc7er160,lp154d61bc7er161,lp154d61bc7er162],[3,2203675773,1104801738,19819993946,60157961857,3207306005,6114104381,300,1257195339,3558394080,30981384300,9670114860,24715775180,13739583448,44212276841,392691014,567917541]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er16,lp154d61bc7er109,lp154d61bc7er68,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er111,lp154d61bc7er74,lp154d61bc7er156,lp154d61bc7er163,lp154d61bc7er164,lp154d61bc7er165,lp154d61bc7er166,lp154d61bc7er167],[6,19340229720,151661950272,8594468963,6114104381,5813596752,600,2514390678,7116788160,2480364582,71235615756,138354770544,-3141528112,58333233042,4407351546,2209603476,1135835082]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er151,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er156,lp154d61bc7er164,lp154d61bc7er168,lp154d61bc7er80,lp154d61bc7er169,lp154d61bc7er170,lp154d61bc7er97,lp154d61bc7er159],[3,9670114860,2203675773,33050886487,91139346157,3207306005,6114104381,300,1257195339,44720967748,29166616521,-392691014,1104801738,567917541,44212276841,38098172460,3558394080]⟩]
private theorem lp154d61bc7ek11:FQ.allOk 16 lp154d61bc7ec11=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec12:List FQ.C:=[⟨[lp154d61bc7er66,lp154d61bc7er67,lp154d61bc7er81,lp154d61bc7er82,lp154d61bc7er84,lp154d61bc7er93,lp154d61bc7er70,lp154d61bc7er71,lp154d61bc7er85,lp154d61bc7er171,lp154d61bc7er94,lp154d61bc7er87,lp154d61bc7er88,lp154d61bc7er89,lp154d61bc7er91,lp154d61bc7er119,lp154d61bc7er172,lp154d61bc7er96],[1,3223371620,734558591,368267246,31609197683,968932792,100,419065113,6349695410,20617948393,12929098875,189305847,6254298381,5163564050,5884380327,20617948393,20617948393,49019840071]⟩,⟨[lp154d61bc7er150,lp154d61bc7er151,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er173,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er85,lp154d61bc7er154,lp154d61bc7er155,lp154d61bc7er156,lp154d61bc7er157,lp154d61bc7er89,lp154d61bc7er174,lp154d61bc7er175],[1,734558591,368267246,3361972778,12101138324,5311827172,2839711059,3808643851,100,419065113,6349695410,3223371620,15893581111,7824553020,189305847,5163564050,5884380327,5311827172]⟩,⟨[lp154d61bc7er150,lp154d61bc7er151,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er173,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er85,lp154d61bc7er154,lp154d61bc7er155,lp154d61bc7er156,lp154d61bc7er95,lp154d61bc7er157,lp154d61bc7er89,lp154d61bc7er175],[20,14691171820,7365344920,161389540792,194947723864,176849107364,80331742488,99710398328,2000,8381302260,126993908200,64467432400,223721536988,62340975168,29421901635,3786116940,103271281000,176849107364]⟩,⟨[lp154d61bc7er150,lp154d61bc7er151,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er173,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er176,lp154d61bc7er154,lp154d61bc7er155,lp154d61bc7er157,lp154d61bc7er159,lp154d61bc7er88,lp154d61bc7er174,lp154d61bc7er175],[3,2203675773,1104801738,33559577394,12829755912,3236090696,8519133177,11425931553,300,1257195339,12699390820,9670114860,47680743333,567917541,3558394080,10774268240,17653140981,15935481516]⟩,⟨[lp154d61bc7er150,lp154d61bc7er151,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er27,lp154d61bc7er173,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er176,lp154d61bc7er154,lp154d61bc7er155,lp154d61bc7er95,lp154d61bc7er157,lp154d61bc7er159,lp154d61bc7er175],[60,44073515460,22096034760,671191547880,397820246088,66964890896,276559505692,240995227464,299131194984,6000,25143906780,253987816400,193402297200,671164610964,88265704905,11358350820,71167881600,530547322092]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er85,lp154d61bc7er153,lp154d61bc7er155,lp154d61bc7er156,lp154d61bc7er163,lp154d61bc7er79,lp154d61bc7er177,lp154d61bc7er178,lp154d61bc7er179,lp154d61bc7er180],[6,19340229720,39639987892,31891370032,6414612010,12228208762,600,2514390678,7116788160,61962768600,118515874322,27479166896,-3141528112,4407351546,2209603476,44212276841,1135835082,44212276841]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er85,lp154d61bc7er153,lp154d61bc7er155,lp154d61bc7er156,lp154d61bc7er163,lp154d61bc7er181,lp154d61bc7er182,lp154d61bc7er80,lp154d61bc7er183,lp154d61bc7er180],[6,19340229720,39639987892,31891370032,6414612010,12228208762,600,2514390678,7116788160,61962768600,118515874322,27479166896,-3141528112,44212276841,4407351546,2209603476,1135835082,44212276841]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er85,lp154d61bc7er153,lp154d61bc7er155,lp154d61bc7er156,lp154d61bc7er163,lp154d61bc7er184,lp154d61bc7er182,lp154d61bc7er185,lp154d61bc7er186,lp154d61bc7er180],[6,19340229720,39639987892,31891370032,6414612010,12228208762,600,2514390678,7116788160,61962768600,118515874322,27479166896,-3141528112,44212276841,4407351546,2209603476,1135835082,44212276841]⟩,⟨[lp154d61bc7er150,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er85,lp154d61bc7er153,lp154d61bc7er154,lp154d61bc7er156,lp154d61bc7er163,lp154d61bc7er187,lp154d61bc7er188,lp154d61bc7er189,lp154d61bc7er190,lp154d61bc7er180,lp154d61bc7er191],[6,39639987892,31891370032,6414612010,12228208762,600,2514390678,7116788160,61962768600,19340229720,27479166896,-3141528112,4407351546,2209603476,10191518406,1135835082,44212276841,31916146409]⟩,⟨[lp154d61bc7er150,lp154d61bc7er16,lp154d61bc7er109,lp154d61bc7er68,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er111,lp154d61bc7er74,lp154d61bc7er156,lp154d61bc7er163,lp154d61bc7er188,lp154d61bc7er189,lp154d61bc7er190,lp154d61bc7er192,lp154d61bc7er193,lp154d61bc7er194],[6,151661950272,8594468963,6114104381,5813596752,600,2514390678,7116788160,2480364582,71235615756,138354770544,-3141528112,2209603476,10191518406,1135835082,4407351546,7888778886,-19340229720]⟩,⟨[lp154d61bc7er150,lp154d61bc7er16,lp154d61bc7er109,lp154d61bc7er68,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er111,lp154d61bc7er74,lp154d61bc7er156,lp154d61bc7er163,lp154d61bc7er188,lp154d61bc7er190,lp154d61bc7er192,lp154d61bc7er193,lp154d61bc7er195,lp154d61bc7er196],[6,151661950272,8594468963,6114104381,5813596752,600,2514390678,7116788160,2480364582,71235615756,138354770544,-3141528112,2209603476,1135835082,4407351546,7888778886,-3744775166,6446743240]⟩,⟨[lp154d61bc7er150,lp154d61bc7er16,lp154d61bc7er68,lp154d61bc7er69,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er111,lp154d61bc7er74,lp154d61bc7er154,lp154d61bc7er156,lp154d61bc7er163,lp154d61bc7er188,lp154d61bc7er190,lp154d61bc7er180,lp154d61bc7er192,lp154d61bc7er197],[15,332527892441,11693716548,7350903071,7183088809,1500,6285976695,17791970400,20567089073,149356684154,22871778285,317154571124,-7853820280,5524008690,2839587705,19721947215,11018378865,25478796015]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er152,lp154d61bc7er27,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er85,lp154d61bc7er176,lp154d61bc7er155,lp154d61bc7er156,lp154d61bc7er198,lp154d61bc7er199,lp154d61bc7er200,lp154d61bc7er201,lp154d61bc7er79,lp154d61bc7er202],[6,19340229720,2209603476,261823363542,109950588454,15329506722,600,2514390678,7116788160,20654256200,83409957842,117336494030,50217339242,89084316164,-70871595442,25873936573,4407351546,1135835082]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er151,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er27,lp154d61bc7er21,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er85,lp154d61bc7er176,lp154d61bc7er155,lp154d61bc7er198,lp154d61bc7er200,lp154d61bc7er203,lp154d61bc7er204],[10,32233716200,7345585910,3682672460,161720457144,16448175184,7398866934,90021070408,1000,4190651130,6218391277,5642922323,38569354518,79627052294,49855199164,-88424553682,13428455567,1893058470]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er27,lp154d61bc7er21,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er85,lp154d61bc7er176,lp154d61bc7er155,lp154d61bc7er198,lp154d61bc7er200,lp154d61bc7er205,lp154d61bc7er79,lp154d61bc7er177,lp154d61bc7er183],[10,32233716200,161720457144,16448175184,7398866934,90021070408,1000,4190651130,6218391277,5642922323,38569354518,79627052294,49855199164,-88424553682,13428455567,7345585910,3682672460,1893058470]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er151,lp154d61bc7er27,lp154d61bc7er21,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er73,lp154d61bc7er176,lp154d61bc7er155,lp154d61bc7er198,lp154d61bc7er200,lp154d61bc7er168,lp154d61bc7er80,lp154d61bc7er169,lp154d61bc7er206,lp154d61bc7er207],[1,3223371620,734558591,10470727069,9824515800,100,419065113,1186131360,23129484107,11942958309,24957159703,5396724296,-17339682605,3364351271,368267246,189305847,16583250094,7263614098]⟩]
private theorem lp154d61bc7ek12:FQ.allOk 17 lp154d61bc7ec12=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec13:List FQ.C:=[⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er151,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er156,lp154d61bc7er200,lp154d61bc7er164,lp154d61bc7er168,lp154d61bc7er80,lp154d61bc7er169,lp154d61bc7er170,lp154d61bc7er97,lp154d61bc7er208],[2,6446743240,1469117182,26109993912,87354185632,1937865584,200,838130226,2372262720,46118256848,12228208762,43900828538,-2299828803,736534492,378611694,49855199164,25398781640,12228208762]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er151,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er155,lp154d61bc7er156,lp154d61bc7er200,lp154d61bc7er168,lp154d61bc7er80,lp154d61bc7er169,lp154d61bc7er97,lp154d61bc7er209],[10,32233716200,7345585910,80694770396,97473861932,40165871244,49855199164,1000,4190651130,11861313600,79627052294,31170487584,-88424553682,13428455567,3682672460,1893058470,126993908200,88424553682]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er151,lp154d61bc7er83,lp154d61bc7er27,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er72,lp154d61bc7er210,lp154d61bc7er155,lp154d61bc7er156,lp154d61bc7er200,lp154d61bc7er168,lp154d61bc7er80,lp154d61bc7er169,lp154d61bc7er97,lp154d61bc7er211],[2,6446743240,1469117182,166275111688,141093156722,66954818040,68892683624,200,2372262720,838130226,164109738158,4255883886,-91777074586,30470252557,736534492,378611694,25398781640,92615204812]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er151,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er103,lp154d61bc7er153,lp154d61bc7er155,lp154d61bc7er200,lp154d61bc7er168,lp154d61bc7er80,lp154d61bc7er169,lp154d61bc7er159,lp154d61bc7er212],[10,32233716200,7345585910,111865257980,66303374348,40165871244,49855199164,1000,4190651130,95823420616,31170487584,79627052294,-88424553682,13428455567,3682672460,1893058470,11861313600,88424553682]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er210,lp154d61bc7er176,lp154d61bc7er156,lp154d61bc7er213,lp154d61bc7er200,lp154d61bc7er214,lp154d61bc7er164,lp154d61bc7er215,lp154d61bc7er79,lp154d61bc7er216,lp154d61bc7er217],[6,19340229720,2209603476,77887298438,71118218598,5813596752,600,735193638,19468124840,46895695448,48032660260,134261034778,17997737564,134724661558,-26161844085,4407351546,1135835082,1779197040]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er152,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er85,lp154d61bc7er200,lp154d61bc7er164,lp154d61bc7er215,lp154d61bc7er79,lp154d61bc7er216,lp154d61bc7er89,lp154d61bc7er218,lp154d61bc7er219,lp154d61bc7er220,lp154d61bc7er88,lp154d61bc7er221,lp154d61bc7er222],[4,12893486480,1473068984,3875731168,400,25398781640,41235928784,121360679596,-19103517617,2938234364,757223388,20654256200,41235928784,127217960760,219251452824,51000584912,1676260452,58015440044]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er152,lp154d61bc7er16,lp154d61bc7er173,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er85,lp154d61bc7er164,lp154d61bc7er215,lp154d61bc7er79,lp154d61bc7er216,lp154d61bc7er89,lp154d61bc7er223,lp154d61bc7er219,lp154d61bc7er220,lp154d61bc7er88,lp154d61bc7er224],[4,12893486480,1473068984,47270388076,8381302260,3875731168,400,25398781640,38888822028,1514446775,2938234364,757223388,20654256200,838130226,44746103192,62018457432,92236513696,57981626564]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er85,lp154d61bc7er200,lp154d61bc7er164,lp154d61bc7er215,lp154d61bc7er79,lp154d61bc7er216,lp154d61bc7er89,lp154d61bc7er223,lp154d61bc7er225,lp154d61bc7er88,lp154d61bc7er208],[2,6446743240,736534492,88990855280,23635194038,1937865584,200,12699390820,28990813282,77426037578,-6490479933,1469117182,378611694,10327128100,419065113,66617803684,46118256848,24800162152]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er152,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er85,lp154d61bc7er156,lp154d61bc7er200,lp154d61bc7er164,lp154d61bc7er215,lp154d61bc7er79,lp154d61bc7er216,lp154d61bc7er89,lp154d61bc7er226,lp154d61bc7er225,lp154d61bc7er88,lp154d61bc7er227,lp154d61bc7er228],[62,199849040440,22832569252,60073833104,6200,393681115420,590849210116,1302134261061,3207045263556,-516333502993,45542632642,11736962514,320140971100,857095450961,754380061601,838816752172,44503881010,63025725014]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er85,lp154d61bc7er200,lp154d61bc7er164,lp154d61bc7er215,lp154d61bc7er79,lp154d61bc7er216,lp154d61bc7er89,lp154d61bc7er226,lp154d61bc7er88,lp154d61bc7er209,lp154d61bc7er229],[6,19340229720,2209603476,17263955624,123707786352,5813596752,600,38098172460,-13170572878,31992087286,-6899486409,4407351546,1135835082,30981384300,49855199164,138354770544,63025772042,2514390678]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er152,lp154d61bc7er16,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er85,lp154d61bc7er200,lp154d61bc7er164,lp154d61bc7er215,lp154d61bc7er79,lp154d61bc7er216,lp154d61bc7er89,lp154d61bc7er226,lp154d61bc7er225,lp154d61bc7er88,lp154d61bc7er211,lp154d61bc7er230],[2,6446743240,736534492,49895548022,1937865584,200,12699390820,16590732206,52625875426,-6490479933,1469117182,378611694,10327128100,25530258068,29417560456,59248433840,4748874732,419065113]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er152,lp154d61bc7er16,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er72,lp154d61bc7er156,lp154d61bc7er200,lp154d61bc7er164,lp154d61bc7er215,lp154d61bc7er79,lp154d61bc7er216,lp154d61bc7er223,lp154d61bc7er225,lp154d61bc7er37,lp154d61bc7er231,lp154d61bc7er97],[2,6446743240,736534492,112626049318,1937865584,200,2372262720,88990855280,28990813282,77426037578,-6490479933,1469117182,378611694,419065113,66617803684,-42872598432,24800162152,25398781640]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er152,lp154d61bc7er16,lp154d61bc7er173,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er85,lp154d61bc7er155,lp154d61bc7er200,lp154d61bc7er215,lp154d61bc7er79,lp154d61bc7er216,lp154d61bc7er89,lp154d61bc7er211,lp154d61bc7er232,lp154d61bc7er88,lp154d61bc7er224],[8,25786972960,2946137968,184032982536,11661907164,7751462336,800,50797563280,1513167616,-39645405836,24126770807,5876468728,1514446776,41308512400,11220894152,1676260452,229219130584,200354762156]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er85,lp154d61bc7er156,lp154d61bc7er213,lp154d61bc7er200,lp154d61bc7er164,lp154d61bc7er215,lp154d61bc7er79,lp154d61bc7er216,lp154d61bc7er89,lp154d61bc7er233,lp154d61bc7er234],[6,19340229720,2209603476,104932142258,67820637198,5813596752,600,38098172460,206175407742,92360329952,238600505106,166092923446,-32043393189,4407351546,1135835082,30981384300,51052438140,2514390678]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er151,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er72,lp154d61bc7er210,lp154d61bc7er176,lp154d61bc7er156,lp154d61bc7er213,lp154d61bc7er200,lp154d61bc7er214,lp154d61bc7er164,lp154d61bc7er235,lp154d61bc7er236],[6,19340229720,4407351546,2209603476,48777417116,12504042282,5813596752,600,7116788160,2514390678,25398781640,43980030050,23123901700,46487314138,20370000284,58812254518,11928267765,1135835082]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er151,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er27,lp154d61bc7er69,lp154d61bc7er78,lp154d61bc7er72,lp154d61bc7er210,lp154d61bc7er176,lp154d61bc7er156,lp154d61bc7er213,lp154d61bc7er200,lp154d61bc7er214,lp154d61bc7er164,lp154d61bc7er162,lp154d61bc7er237],[6,19340229720,4407351546,2209603476,48777417116,12504042282,5813596752,600,7116788160,2514390678,25398781640,43980030050,23123901700,46487314138,20370000284,58812254518,1135835082,11928267765]⟩]
private theorem lp154d61bc7ek13:FQ.allOk 17 lp154d61bc7ec13=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec14:List FQ.C:=[⟨[lp154d61bc7er150,lp154d61bc7er151,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er176,lp154d61bc7er213,lp154d61bc7er198,lp154d61bc7er200,lp154d61bc7er214,lp154d61bc7er238,lp154d61bc7er194,lp154d61bc7er239],[6,4407351546,2209603476,85706463176,42680245128,20364241091,1420107793,600,2514390678,7116788160,25398781640,6208443363,12378865025,-19152316576,14440024408,-24145403282,-19340229720,1135835082]⟩,⟨[lp154d61bc7er150,lp154d61bc7er151,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er176,lp154d61bc7er213,lp154d61bc7er198,lp154d61bc7er200,lp154d61bc7er214,lp154d61bc7er195,lp154d61bc7er196,lp154d61bc7er239],[6,4407351546,2209603476,85706463176,42680245128,20364241091,1420107793,600,2514390678,7116788160,25398781640,6208443363,12378865025,-19152316576,14440024408,-17698660042,6446743240,1135835082]⟩,⟨[lp154d61bc7er150,lp154d61bc7er151,lp154d61bc7er152,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er21,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er73,lp154d61bc7er176,lp154d61bc7er156,lp154d61bc7er213,lp154d61bc7er198,lp154d61bc7er200,lp154d61bc7er240,lp154d61bc7er197,lp154d61bc7er239],[6,4407351546,2209603476,42386389952,86000318352,21784348884,600,2514390678,7116788160,17399713233,31198686051,51960193221,13428455567,13798972818,-4712292168,4805173562,19340229720,1135835082]⟩]
private theorem lp154d61bc7ek14:FQ.allOk 17 lp154d61bc7ec14=true:=by decide +kernel
@[reducible] private noncomputable def lp154d61bc7ec15:List FQ.C:=[⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er27,lp154d61bc7er173,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er176,lp154d61bc7er155,lp154d61bc7er163,lp154d61bc7er79,lp154d61bc7er177,lp154d61bc7er241,lp154d61bc7er179,lp154d61bc7er242],[60,193402297200,671191547880,397820246088,66964890896,276559505692,240995227464,299131194984,6000,25143906780,71167881600,253987816400,477762313764,322282933608,44073515460,22096034760,132636830523,11358350820,132636830523]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er27,lp154d61bc7er173,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er176,lp154d61bc7er155,lp154d61bc7er163,lp154d61bc7er243,lp154d61bc7er182,lp154d61bc7er80,lp154d61bc7er183,lp154d61bc7er242],[60,193402297200,671191547880,397820246088,66964890896,276559505692,240995227464,299131194984,6000,25143906780,71167881600,253987816400,477762313764,322282933608,132636830523,44073515460,22096034760,11358350820,132636830523]⟩,⟨[lp154d61bc7er150,lp154d61bc7er67,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er27,lp154d61bc7er173,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er176,lp154d61bc7er155,lp154d61bc7er163,lp154d61bc7er244,lp154d61bc7er182,lp154d61bc7er185,lp154d61bc7er186,lp154d61bc7er242],[60,193402297200,671191547880,397820246088,66964890896,276559505692,240995227464,299131194984,6000,25143906780,71167881600,253987816400,477762313764,322282933608,132636830523,44073515460,22096034760,11358350820,132636830523]⟩,⟨[lp154d61bc7er150,lp154d61bc7er120,lp154d61bc7er16,lp154d61bc7er173,lp154d61bc7er21,lp154d61bc7er93,lp154d61bc7er78,lp154d61bc7er71,lp154d61bc7er72,lp154d61bc7er176,lp154d61bc7er111,lp154d61bc7er154,lp154d61bc7er156,lp154d61bc7er245,lp154d61bc7er246,lp154d61bc7er247,lp154d61bc7er189,lp154d61bc7er248,lp154d61bc7er242],[3,32177564684,19982954854,14042986978,3992688033,6899486409,300,1257195339,3558394080,10549273886,3225175401,9670114860,1382012710,7412038260,2203675773,1104801738,29688020067,567917541,6148065216]⟩]
private theorem lp154d61bc7ek15:FQ.allOk 18 lp154d61bc7ec15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x312:Rules53 .f 256 ⟨21586897184,20617964392,-23059128424,4599657606,14213837595,-18813479202,-1514446775,0,3223371620,30000005000,419065113,1186131360,-9722205507,100,734558591,368267246,189305847⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp154d61bc7ek7 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp154d61bc7ek5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp154d61bc7ek0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ur ue erz az hz.hw t0 y0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp154d61bc7ek0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ur ezr erz az hz.hw t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp154d61bc7ek0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp154d61bc7ek2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d2x0
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp154d61bc7ek0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp154d61bc7ek2 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp154d61bc7ek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp154d61bc7ek2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp154d61bc7ek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp154d61bc7ek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x2 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp154d61bc7ek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp154d61bc7ek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x2 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut av erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d3x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp154d61bc7ek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp154d61bc7ek2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.q.ha h.bi h.cz ut erz t0 y0 d1x0 d1x2 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut ue erz t0 y0 d1x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp154d61bc7ek0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp154d61bc7ek2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp154d61bc7ek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp154d61bc7ek2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez ezr erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp154d61bc7ek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp154d61bc7ek2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp154d61bc7ek0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp154d61bc7ek2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp154d61bc7ek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp154d61bc7ek2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz t0 y0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp154d61bc7ek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp154d61bc7ek2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d2x0
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp154d61bc7ek3 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp154d61bc7ek7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 lp154d61bc7ek0 1 d1x0 d4x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp154d61bc7ek7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hK h.so h.cz h.pay.pos ut ay ez y0 d0x0 d1x0 d2x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp154d61bc7ek7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp154d61bc7ek7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez tf y0 d1x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.floor ut ez tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.floor ut ez tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp154d61bc7ek0 0 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp154d61bc7ek3 0 h.q.hv.1 ez kwz tf d4x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lp154d61bc7ek1 0 d1x0 d3x0 d5x0)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp154d61bc7ek7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos kwz y0 d0x0 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp154d61bc7ek7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos y0 d0x0 d3x0 d4x0 d5x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp154d61bc7ek3 0 h.q.hv.1 ez kwz tf d4x0)
       ·rcases step53 T (15) with d5x0|d5x0
        ·rcases h.neg hz with d6x0|⟨d6x0,d6x1⟩
         ·rcases step53 T (10) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz uk tf y0 d0x0 d2x1 d3x0 d3x2 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp154d61bc7ek7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk tf y0 d0x0 d3x0 d6x0 d7x0
         ·rcases splitGap53 h.modT (by decide) (3) with d7x0|d7x0
          ·rcases splitMultiple53 hb0 (by decide) (-2) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz um kwz y0 d0x0 d2x1 d3x2 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz um kwz y0 d0x0 d2x1 d3x2 d4x0 d6x0 d7x0 d8x0
          ·exact False.elim (FQ.f2 lp154d61bc7ek1 1 d3x0 d5x0 d7x0)
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lp154d61bc7ek1 2 um d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp154d61bc7ek7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk kwz y0 d0x0 d4x0 d6x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp154d61bc7ek7 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 tf y0 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp154d61bc7ek7 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz tf y0 d0x0 d0x5 ve d1x1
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut cm hg ie z0x1 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek11 5 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut cm hg ie z0x0 z0x1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek11 5 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp154d61bc7ek0 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek11 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek11 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek11 7 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp154d61bc7ek15 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp154d61bc7ek15 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp154d61bc7ek15 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek11 8 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ur ue ie hk g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp154d61bc7ek15 3 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 8 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp154d61bc7ek0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 9 ζ h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ur ue ie hk xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 10 ζ h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ur ue ie hk xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 11 ζ h.q.hi h.q.hs h.bi h.so h.cz h.pay.pos h.pay.pole.1 ur ue cm ie hk xmu y d0x0 d1x0 d2x1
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
   ·exact False.elim (FQ.f8 lp154d61bc7ek5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp154d61bc7ek5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 12 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·rcases step53 k (165) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lp154d61bc7ek5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek12 15 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp154d61bc7ek11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg ie high.eq wax0 wax1 wax2 d1x0 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp154d61bc7ek0 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·exact False.elim (FQ.f7 lp154d61bc7ek4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (798) with d4x0|d4x0
        ·exact False.elim (FQ.f9 lp154d61bc7ek6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d4x0)
        ·rcases step53 k (213) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 5 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 6 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0 d5x0
       ·exact False.elim (FQ.f7 lp154d61bc7ek4 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact False.elim (FQ.f1 lp154d61bc7ek0 1 d0x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact False.elim (FQ.f2 lp154d61bc7ek1 3 ay d3x1 d4x0)
        ·rcases step53 p (829) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 8 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x3 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 10 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 11 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp154d61bc7ek5 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 12 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0
     ·exact False.elim (FQ.f6 lp154d61bc7ek3 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 13 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 13 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek13 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek14 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek14 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp154d61bc7ek14 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie lm la high.eq g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x312

section ProofsLocalPay71PriceProofF12863x162y0r3
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp7f584fe010r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp7f584fe010r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp7f584fe010r2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def lp7f584fe010r3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def lp7f584fe010r4:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp7f584fe010r5:FQ.R:=.le (.v 1) (.k 21)
private noncomputable def lp7f584fe010r6:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 1) (.v 0))
private noncomputable def lp7f584fe010r7:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp7f584fe010r8:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp7f584fe010r9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp7f584fe010r10:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def lp7f584fe010r11:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def lp7f584fe010r12:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp7f584fe010r13:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp7f584fe010r14:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp7f584fe010r15:FQ.R:=.le (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.neg (.k 128))
private noncomputable def lp7f584fe010r16:FQ.R:=.le (.v 1) (.add (.v 2) (.v 4))
private noncomputable def lp7f584fe010r17:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 15))
private noncomputable def lp7f584fe010r18:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def lp7f584fe010r19:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def lp7f584fe010r20:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp7f584fe010r21:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lp7f584fe010r22:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 16))
private noncomputable def lp7f584fe010r23:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp7f584fe010r24:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp7f584fe010r25:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def lp7f584fe010r26:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def lp7f584fe010r27:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp7f584fe010r28:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp7f584fe010r29:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp7f584fe010r30:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp7f584fe010r31:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp7f584fe010r32:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp7f584fe010r33:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp7f584fe010r34:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp7f584fe010r35:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp7f584fe010r36:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp7f584fe010r37:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp7f584fe010r38:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp7f584fe010r39:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp7f584fe010r40:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp7f584fe010r41:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp7f584fe010r42:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp7f584fe010r43:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp7f584fe010r44:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def lp7f584fe010r45:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def lp7f584fe010r46:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp7f584fe010r47:FQ.R:=.eq (.v 4) (.k 128)
private noncomputable def lp7f584fe010r48:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 128))
private noncomputable def lp7f584fe010r49:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp7f584fe010r50:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp7f584fe010r51:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 42))
private noncomputable def lp7f584fe010r52:FQ.R:=.le (.v 8) (.k 373)
private noncomputable def lp7f584fe010r53:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (1095310805) (.v 3))) (.mul (18107656758) (.sub (.v 4) (.v 5)))) (.mul (-19202967163) (.v 6))) (.mul (-934465247) (.sub (.v 7) (.v 5)))) (.mul (1543552109) (.v 8))) (.mul (861795946) (.v 9))) (.mul (1544960143) (.v 10))) (.mul (10) (.v 11))) (.mul (1006043660) (.v 12))) (.mul (1117990251) (.v 13))) (.mul (116808180) (.v 14))) (.k 0)
private noncomputable def lp7f584fe010r54:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp7f584fe010r55:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def lp7f584fe010r56:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def lp7f584fe010r57:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp7f584fe010r58:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp7f584fe010r59:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp7f584fe010r60:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp7f584fe010r61:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp7f584fe010r62:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp7f584fe010r63:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp7f584fe010r64:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp7f584fe010r65:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp7f584fe010r66:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.neg (.k 2)))
private noncomputable def lp7f584fe010r67:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp7f584fe010r68:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7f584fe010r69:FQ.R:=.le (.mul (128) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7f584fe010r70:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp7f584fe010r71:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp7f584fe010r72:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp7f584fe010r73:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp7f584fe010r74:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp7f584fe010r75:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp7f584fe010r76:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp7f584fe010r77:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp7f584fe010r78:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp7f584fe010r79:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp7f584fe010r80:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp7f584fe010r81:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp7f584fe010r82:FQ.R:=.le (.mul (2) (.add (.k 16) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7f584fe010r83:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp7f584fe010r84:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp7f584fe010r85:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp7f584fe010r86:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp7f584fe010r87:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp7f584fe010r88:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp7f584fe010r89:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp7f584fe010r90:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp7f584fe010r91:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp7f584fe010r92:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp7f584fe010r93:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7f584fe010r94:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp7f584fe010r95:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp7f584fe010r96:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp7f584fe010r97:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp7f584fe010r98:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp7f584fe010r99:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp7f584fe010r100:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp7f584fe010r101:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp7f584fe010r102:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 10))
private noncomputable def lp7f584fe010r103:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp7f584fe010r104:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 4)
private noncomputable def lp7f584fe010r105:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp7f584fe010r106:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp7f584fe010r107:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp7f584fe010r108:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp7f584fe010r109:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp7f584fe010r110:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp7f584fe010r111:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp7f584fe010r112:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp7f584fe010r113:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp7f584fe010r114:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp7f584fe010r115:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp7f584fe010r116:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp7f584fe010r117:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp7f584fe010r118:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp7f584fe010r119:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp7f584fe010r120:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp7f584fe010r121:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp7f584fe010r122:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp7f584fe010r123:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp7f584fe010r124:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lp7f584fe010r125:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp7f584fe010r126:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp7f584fe010r127:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp7f584fe010r128:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp7f584fe010r129:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp7f584fe010r130:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp7f584fe010r131:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp7f584fe010r132:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp7f584fe010r133:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lp7f584fe010r134:FQ.R:=.le (.v 4) (.k 33)
private noncomputable def lp7f584fe010r135:FQ.R:=.le (.add (.k 33) (.k 1)) (.v 4)
private noncomputable def lp7f584fe010r136:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (1095310805) (.v 3))) (.mul (18107656758) (.sub (.v 4) (.v 5)))) (.mul (-19202967163) (.v 6))) (.mul (-934465247) (.sub (.v 7) (.v 5)))) (.mul (1543552109) (.v 8))) (.mul (30000000120) (.v 6))) (.mul (861795946) (.v 9))) (.mul (1544960143) (.v 10))) (.mul (-10882390586) (.v 11))) (.mul (10) (.v 12))) (.mul (1006043660) (.v 13))) (.mul (1117990251) (.v 14))) (.mul (116808180) (.v 15))) (.k 0)
private noncomputable def lp7f584fe010r137:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def lp7f584fe010r138:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def lp7f584fe010r139:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp7f584fe010r140:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def lp7f584fe010r141:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def lp7f584fe010r142:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp7f584fe010r143:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp7f584fe010r144:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def lp7f584fe010r145:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp7f584fe010r146:FQ.R:=.le (.mul (-15) (.k 128)) (.v 15)
private noncomputable def lp7f584fe010r147:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp7f584fe010r148:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp7f584fe010r149:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp7f584fe010r150:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def lp7f584fe010r151:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def lp7f584fe010r152:FQ.R:=.le (.mul (3) (.k 128)) (.v 14)
private noncomputable def lp7f584fe010r153:FQ.R:=.le (.mul (30) (.k 128)) (.v 15)
private noncomputable def lp7f584fe010r154:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp7f584fe010r155:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def lp7f584fe010r156:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp7f584fe010r157:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp7f584fe010r158:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp7f584fe010r159:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp7f584fe010r160:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lp7f584fe010r161:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp7f584fe010r162:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp7f584fe010r163:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp7f584fe010r164:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp7f584fe010r165:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 15)
private noncomputable def lp7f584fe010r166:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp7f584fe010r167:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp7f584fe010r168:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp7f584fe010r169:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp7f584fe010r170:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp7f584fe010r171:FQ.R:=.le (.neg (.k 128)) (.v 14)
private noncomputable def lp7f584fe010r172:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def lp7f584fe010r173:FQ.R:=.le (.mul (-10) (.k 128)) (.v 15)
private noncomputable def lp7f584fe010r174:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp7f584fe010r175:FQ.R:=.le (.v 16) (.mul (2) (.k 128))
private noncomputable def lp7f584fe010r176:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def lp7f584fe010r177:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def lp7f584fe010r178:FQ.R:=.le (.v 16) (.mul (3) (.k 128))
private noncomputable def lp7f584fe010r179:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def lp7f584fe010r180:FQ.R:=.le (.mul (6) (.k 128)) (.v 15)
private noncomputable def lp7f584fe010r181:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def lp7f584fe010r182:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp7f584fe010r183:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def lp7f584fe010r184:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp7f584fe010r185:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lp7f584fe010r186:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp7f584fe010r187:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp7f584fe010r188:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp7f584fe010r189:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def lp7f584fe010r190:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp7f584fe010r191:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def lp7f584fe010r192:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp7f584fe010r193:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp7f584fe010r194:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def lp7f584fe010r195:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def lp7f584fe010r196:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def lp7f584fe010r197:FQ.R:=.le (.mul (-13) (.k 128)) (.v 15)
private noncomputable def lp7f584fe010r198:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def lp7f584fe010r199:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def lp7f584fe010r200:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def lp7f584fe010r201:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def lp7f584fe010r202:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def lp7f584fe010r203:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lp7f584fe010r204:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lp7f584fe010r205:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp7f584fe010r206:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp7f584fe010r207:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp7f584fe010r208:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp7f584fe010r209:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def lp7f584fe010r210:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def lp7f584fe010r211:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp7f584fe010r212:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def lp7f584fe010r213:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lp7f584fe010r214:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp7f584fe010r215:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp7f584fe010r216:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7f584fe010r217:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp7f584fe010r218:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp7f584fe010r219:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp7f584fe010r220:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp7f584fe010r221:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp7f584fe010r222:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7f584fe010r223:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def lp7f584fe010r224:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7f584fe010r225:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def lp7f584fe010r226:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def lp7f584fe010r227:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def lp7f584fe010r228:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def lp7f584fe010r229:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp7f584fe010r230:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def lp7f584fe010r231:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def lp7f584fe010r232:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def lp7f584fe010r233:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp7f584fe010r234:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp7f584fe010c0:List FQ.C:=[⟨[lp7f584fe010r0,lp7f584fe010r1],[1,1]⟩,⟨[lp7f584fe010r1,lp7f584fe010r0],[1,1]⟩,⟨[lp7f584fe010r2,lp7f584fe010r3],[1,1]⟩]
private theorem lp7f584fe010k0:FQ.allOk 1 lp7f584fe010c0=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c1:List FQ.C:=[⟨[lp7f584fe010r4,lp7f584fe010r5,lp7f584fe010r6],[1,1,1]⟩,⟨[lp7f584fe010r1,lp7f584fe010r7,lp7f584fe010r8],[1,2,1]⟩,⟨[lp7f584fe010r9,lp7f584fe010r10,lp7f584fe010r11],[2,1,1]⟩]
private theorem lp7f584fe010k1:FQ.allOk 2 lp7f584fe010c1=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c2:List FQ.C:=[⟨[lp7f584fe010r12,lp7f584fe010r13],[1,1]⟩]
private theorem lp7f584fe010k2:FQ.allOk 3 lp7f584fe010c2=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c3:List FQ.C:=[⟨[lp7f584fe010r9,lp7f584fe010r14,lp7f584fe010r15,lp7f584fe010r16,lp7f584fe010r17],[4,4,1,4,4]⟩,⟨[lp7f584fe010r18,lp7f584fe010r19,lp7f584fe010r20,lp7f584fe010r21,lp7f584fe010r22],[1,4,-4,4,4]⟩]
private theorem lp7f584fe010k3:FQ.allOk 5 lp7f584fe010c3=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c4:List FQ.C:=[⟨[lp7f584fe010r4,lp7f584fe010r23,lp7f584fe010r24,lp7f584fe010r25,lp7f584fe010r26],[4,4,4,1,4]⟩,⟨[lp7f584fe010r9,lp7f584fe010r14,lp7f584fe010r27,lp7f584fe010r28,lp7f584fe010r29,lp7f584fe010r30],[2,1,1,1,-3,1]⟩]
private theorem lp7f584fe010k4:FQ.allOk 6 lp7f584fe010c4=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c5:List FQ.C:=[⟨[lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r31,lp7f584fe010r32,lp7f584fe010r33,lp7f584fe010r34,lp7f584fe010r35,lp7f584fe010r36,lp7f584fe010r37],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp7f584fe010r4,lp7f584fe010r38,lp7f584fe010r39,lp7f584fe010r32,lp7f584fe010r40,lp7f584fe010r41,lp7f584fe010r42,lp7f584fe010r43,lp7f584fe010r44],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp7f584fe010r4,lp7f584fe010r38,lp7f584fe010r39,lp7f584fe010r32,lp7f584fe010r40,lp7f584fe010r41,lp7f584fe010r42,lp7f584fe010r43,lp7f584fe010r45],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp7f584fe010k5:FQ.allOk 8 lp7f584fe010c5=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c6:List FQ.C:=[⟨[lp7f584fe010r9,lp7f584fe010r14,lp7f584fe010r31,lp7f584fe010r46,lp7f584fe010r47,lp7f584fe010r48,lp7f584fe010r49,lp7f584fe010r50,lp7f584fe010r51,lp7f584fe010r52],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lp7f584fe010k6:FQ.allOk 9 lp7f584fe010c6=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c7:List FQ.C:=[⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r57,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r59,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r62,lp7f584fe010r63,lp7f584fe010r64,lp7f584fe010r65,lp7f584fe010r66],[6,9261312654,6036261960,6707941506,115217802978,60722660518,4059552104,4059552104,60,5170775676,51519574533,107098701170,700849080,42249813675,163761773584,19452145257]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r63,lp7f584fe010r64,lp7f584fe010r68,lp7f584fe010r65,lp7f584fe010r69,lp7f584fe010r70],[4,6174208436,4024174640,4471961004,1600,120000012000,40,3447183784,34346383022,467232720,28166542450,76811870252,119999988000,6234870725,8119104208]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r57,lp7f584fe010r4,lp7f584fe010r39,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r59,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r71,lp7f584fe010r63,lp7f584fe010r64,lp7f584fe010r72],[2,3087104218,2012087320,2235980502,38405934326,2391103311,16811876252,19202967563,19202967563,20,1723591892,17173191511,6484048419,233616360,14083271225,53549350585]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r71,lp7f584fe010r63,lp7f584fe010r74,lp7f584fe010r75,lp7f584fe010r76,lp7f584fe010r77,lp7f584fe010r78],[2,3087104218,2012087320,2235980502,60000006000,20,1723591892,3089920286,6484048419,233616360,53549350585,59999994000,19202967563,34346383022,38405934326]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r57,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r62,lp7f584fe010r63,lp7f584fe010r64,lp7f584fe010r79,lp7f584fe010r65,lp7f584fe010r66],[2,3087104218,2012087320,2235980502,38405934326,21594070874,20,1723591892,17173191511,38405935126,233616360,14083271225,4059552104,59999994000,6484048419]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r62,lp7f584fe010r63,lp7f584fe010r64,lp7f584fe010r79,lp7f584fe010r68,lp7f584fe010r65,lp7f584fe010r69],[4,6174208436,4024174640,4471961004,120000010400,40,3447183784,34346383022,1600,467232720,28166542450,8119104208,76811868652,119999988000,6234870325]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r80,lp7f584fe010r63,lp7f584fe010r81,lp7f584fe010r75,lp7f584fe010r77,lp7f584fe010r78,lp7f584fe010r82],[1,1543552109,1006043660,1117990251,27970226948,10,861795946,1544960143,2029776052,116808180,4205094673,21735350223,17173191511,6234870325,12968096838]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r57,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r59,lp7f584fe010r60,lp7f584fe010r62,lp7f584fe010r63,lp7f584fe010r65,lp7f584fe010r77,lp7f584fe010r83,lp7f584fe010r66],[6,9261312654,6036261960,6707941506,115217802978,60722660518,4059552104,4059552104,60,5170775676,107098701170,700849080,163761773584,84499627350,9269760858,19452145257]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r57,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r59,lp7f584fe010r60,lp7f584fe010r63,lp7f584fe010r65,lp7f584fe010r77,lp7f584fe010r68,lp7f584fe010r83,lp7f584fe010r69],[12,18522625308,12072523920,13415883012,16238203616,335642723376,8119104208,8119104208,120,10341551352,1401698160,327523547168,168999254700,214197402340,18539521716,14645060071]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r57,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r60,lp7f584fe010r84,lp7f584fe010r85,lp7f584fe010r63,lp7f584fe010r65,lp7f584fe010r68,lp7f584fe010r74,lp7f584fe010r86],[1,1543552109,1006043660,1117990251,6234870325,23765132275,10,861795946,7848400500,6234870725,116808180,29999997000,12968096838,4205094673,1544960143]⟩]
private theorem lp7f584fe010k7:FQ.allOk 15 lp7f584fe010c7=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c8:List FQ.C:=[⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r87,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r73,lp7f584fe010r89,lp7f584fe010r90,lp7f584fe010r91,lp7f584fe010r92,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r95,lp7f584fe010r96],[12,18522625308,12072523920,13415883012,29531736392,120,179480582904,18539521716,13853027052,14605755960,110536902424,102662784612,82939571731,1401698160,3447183784,231188339664]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r73,lp7f584fe010r61,lp7f584fe010r92,lp7f584fe010r97,lp7f584fe010r98,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r99,lp7f584fe010r100],[4,6174208436,4024174640,4471961004,9042003728,5018210488,40,6054385754,125454818,34220928204,43014984716,68519633012,14126135245,467232720,1723591892,17235918920]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r87,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r101,lp7f584fe010r102],[4,6174208436,4024174640,4471961004,120651434040,80815118048,12217708432,40,17235918920,34346383022,111534617728,14126135245,467232720,28166542450,1723591892,250909636]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r59,lp7f584fe010r103,lp7f584fe010r61,lp7f584fe010r91,lp7f584fe010r97,lp7f584fe010r98,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r101,lp7f584fe010r104],[12,18522625308,12072523920,13415883012,54070533292,120,8617959460,103039149066,88360882056,144437500432,35043082472,16524527355,1401698160,84499627350,861795946,154370541372]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r73,lp7f584fe010r89,lp7f584fe010r92,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r105,lp7f584fe010r106],[20,30871042180,20120873200,22359805020,197450249640,45941678200,200,147268136760,30899202860,120922536140,232193183180,90777625920,70630676225,2336163600,3054427108,5563532352]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r87,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r108,lp7f584fe010r109],[4,6174208436,4024174640,4471961004,69194586916,11871442368,12217708432,8367049824,40,34346383022,59826860968,14126135245,467232720,28166542450,25853878380,1723591892]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r87,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r92,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r110],[12,18522625308,12072523920,13415883012,103597002596,36653125296,68762191404,120,34471837840,69138555858,33900593208,127772826144,42378405735,1401698160,50599034142,861795946]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r87,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r111],[12,18522625308,12072523920,13415883012,104168247228,1142489264,36653125296,102662784612,120,17235918920,103039149066,162244663984,42378405735,1401698160,84499627350,430897973]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r39,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r112,lp7f584fe010r100],[4,6174208436,4024174640,4471961004,120902343676,5018210488,68597409616,34220928204,40,34346383022,111534617728,14126135245,467232720,28166542450,1723591892,17235918920]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r91,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r113,lp7f584fe010r101],[40,61742084360,40241746400,44719610040,1322105046775,798114795040,400,173613737380,343463830220,120922536140,1110327984560,141261352450,4672327200,281665424500,62727409,17173191511]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r73,lp7f584fe010r61,lp7f584fe010r91,lp7f584fe010r92,lp7f584fe010r97,lp7f584fe010r98,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r106],[4,6174208436,4024174640,4471961004,41004736324,40,17235918920,6054385754,125454818,12217708432,34220928204,19670211580,22920730468,14126135245,467232720,1723591892]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r92,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r108,lp7f584fe010r113,lp7f584fe010r109],[20,30871042180,20120873200,22359805020,209389379880,132602397200,200,109777707790,61954207320,238045762680,70630676225,2336163600,78878504930,37636578660,3054427108,5563532352]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r73,lp7f584fe010r61,lp7f584fe010r91,lp7f584fe010r92,lp7f584fe010r97,lp7f584fe010r98,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r110],[12,18522625308,12072523920,13415883012,140250127892,120,34471837840,18163157262,376364454,36653125296,102662784612,59010634740,68762191404,42378405735,1401698160,861795946]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r73,lp7f584fe010r61,lp7f584fe010r91,lp7f584fe010r92,lp7f584fe010r97,lp7f584fe010r98,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r111],[12,18522625308,12072523920,13415883012,140250127892,120,17235918920,18163157262,376364454,36653125296,102662784612,59010634740,103234029244,42378405735,1401698160,430897973]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r92,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r114,lp7f584fe010r100],[4,6174208436,4024174640,4471961004,34895882108,5018210488,51283714092,40,16937331070,17409051952,42590942048,14126135245,467232720,10757490498,1723591892,17235918920]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r91,lp7f584fe010r97,lp7f584fe010r98,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r113,lp7f584fe010r101],[40,61742084360,40241746400,44719610040,923047649255,400,173613737380,343463830220,120922536140,711270587040,399057397520,141261352450,4672327200,281665424500,62727409,17173191511]⟩]
private theorem lp7f584fe010k8:FQ.allOk 16 lp7f584fe010c8=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c9:List FQ.C:=[⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r91,lp7f584fe010r92,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r106],[4,6174208436,4024174640,4471961004,41004736324,22920730468,40,17235918920,23046185286,12217708432,11300197736,42590942048,14126135245,467232720,16866344714,1723591892]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r91,lp7f584fe010r92,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r110],[12,18522625308,12072523920,13415883012,140250127892,68762191404,120,34471837840,69138555858,36653125296,33900593208,127772826144,42378405735,1401698160,50599034142,861795946]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r91,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r111],[12,18522625308,12072523920,13415883012,140821372524,1142489264,102662784612,120,17235918920,103039149066,36653125296,162244663984,42378405735,1401698160,84499627350,430897973]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r115,lp7f584fe010r92,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r113,lp7f584fe010r116],[40,61742084360,40241746400,44719610040,315278168445,321659662390,400,181918836920,37636578660,105090125310,476091525360,141261352450,4672327200,120120431200,7990683149,9245235771]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r92,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r113,lp7f584fe010r117,lp7f584fe010r100],[260,401323548340,261571351600,290677465260,2610775674660,2615635428860,2600,1057300770430,1175214126000,2724785484000,918198790925,30370126800,655611133250,1090643728,18490471542,772338173520]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r91,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r118],[12,18522625308,12072523920,13415883012,140821372524,1142489264,102662784612,120,17235918920,103039149066,36653125296,162244663984,42378405735,1401698160,84499627350,430897973]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r39,lp7f584fe010r87,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r91,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r108,lp7f584fe010r119],[4,6174208436,4024174640,4471961004,11871442368,3850660208,8367049824,40,34346383022,8367048224,59826860968,14126135245,467232720,28166542450,25853878380,1723591892]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r87,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r98,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r120,lp7f584fe010r65,lp7f584fe010r101],[20,30871042180,20120873200,22359805020,44015896335,60461268070,200,90570513230,171731915110,550145799560,70630676225,2336163600,140832712250,62727409,710643312950,8555232051]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r121,lp7f584fe010r61,lp7f584fe010r98,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r65,lp7f584fe010r105,lp7f584fe010r106],[20,30871042180,20120873200,22359805020,106672623720,200,147268136760,125520559460,171731915110,90777625920,70630676225,2336163600,140832712250,599999940000,3054427108,5563532352]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r87,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r120,lp7f584fe010r65,lp7f584fe010r109],[4,6174208436,4024174640,4471961004,43340708536,7517003272,34220928204,40,34346383022,55126155808,14126135245,467232720,28166542450,470070516,2230673112,1253521376]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r87,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r121,lp7f584fe010r61,lp7f584fe010r98,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r65,lp7f584fe010r110],[12,18522625308,12072523920,13415883012,44586367856,36653125296,120,34471837840,102662784612,103039149066,127772826144,42378405735,1401698160,84499627350,323346838704,861795946]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r122,lp7f584fe010r97,lp7f584fe010r98,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r65,lp7f584fe010r114,lp7f584fe010r100],[4,6174208436,4024174640,4471961004,63674555556,40,31837277778,5018210488,20085901404,22505040644,14126135245,467232720,25657437206,79828185192,1723591892,17235918920]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r87,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r98,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r65,lp7f584fe010r123,lp7f584fe010r101],[40,61742084360,40241746400,44719610040,92422711300,120922536140,400,173613737380,343463830220,1110327984560,141261352450,4672327200,281665424500,1422541174080,62727409,17173191511]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r91,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r65,lp7f584fe010r105,lp7f584fe010r106],[60,92613126540,60362619600,67079415060,661836616000,600,407061476740,515195745330,34742933540,341818744840,211892028675,7008490800,422498136750,1081619396780,7426134647,18427743733]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r87,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r65,lp7f584fe010r110],[12,18522625308,12072523920,13415883012,69696409388,36653125296,102662784612,120,34471837840,103039149066,127772826144,42378405735,1401698160,84499627350,67801186416,861795946]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r87,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r120,lp7f584fe010r65,lp7f584fe010r116],[4,6174208436,4024174640,4471961004,43340708536,7517003272,34220928204,40,34346383022,55126155808,14126135245,467232720,28166542450,470070516,2230673112,1253521376]⟩]
private theorem lp7f584fe010k9:FQ.allOk 16 lp7f584fe010c9=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c10:List FQ.C:=[⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r120,lp7f584fe010r65,lp7f584fe010r117,lp7f584fe010r100],[500,771776054500,503021830000,558995125500,2785863987300,7310230258940,5000,4293297877750,5236616257760,1765766905625,58404090000,3520817806250,1090643728,4526765984480,35726390462,1516307116720]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r87,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r98,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r65,lp7f584fe010r117,lp7f584fe010r101],[120,185226253080,120725239200,134158830120,274759037540,366531252960,1200,515823019420,1030391490660,3330983953680,423784057350,14016981600,844996273500,4260096233160,62727409,51331392306]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r87,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r118],[12,18522625308,12072523920,13415883012,104168247228,1142489264,36653125296,102662784612,120,17235918920,103039149066,162244663984,42378405735,1401698160,84499627350,430897973]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r73,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r120,lp7f584fe010r75,lp7f584fe010r124,lp7f584fe010r77,lp7f584fe010r78,lp7f584fe010r125,lp7f584fe010r112],[60,92613126540,60362619600,67079415060,1190619334600,600,92697608580,211892028675,7008490800,13941827216,2038240843280,1234466688920,1030391490660,486866335500,2744006277620,11912051164]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r73,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r120,lp7f584fe010r75,lp7f584fe010r124,lp7f584fe010r77,lp7f584fe010r78,lp7f584fe010r125,lp7f584fe010r114],[20,30871042180,20120873200,22359805020,238045762680,200,30899202860,70630676225,2336163600,2661933878,599999940000,272514966060,343463830220,192068906410,716134573140,5956025582]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r73,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r120,lp7f584fe010r75,lp7f584fe010r124,lp7f584fe010r77,lp7f584fe010r78,lp7f584fe010r125,lp7f584fe010r116],[60,92613126540,60362619600,67079415060,714137288040,600,92697608580,211892028675,7008490800,13941827216,1799999820000,757984642360,1030391490660,486866335500,2029283207780,11912051164]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r73,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r120,lp7f584fe010r75,lp7f584fe010r124,lp7f584fe010r77,lp7f584fe010r78,lp7f584fe010r125,lp7f584fe010r117],[60,92613126540,60362619600,67079415060,654577032220,600,92697608580,211892028675,7008490800,7985801634,1799999820000,757984642360,1030391490660,516646463410,2029283207780,2978012791]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r73,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r120,lp7f584fe010r75,lp7f584fe010r124,lp7f584fe010r77,lp7f584fe010r78,lp7f584fe010r125,lp7f584fe010r118],[20,30871042180,20120873200,22359805020,238045762680,200,30899202860,70630676225,2336163600,3120089692,599999940000,267933407920,343463830220,185196569200,706971456860,458155814]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r87,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r98,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r126,lp7f584fe010r65,lp7f584fe010r101],[20,30871042180,20120873200,22359805020,44015896335,61088542160,200,89943239140,171731915110,551400347740,70630676225,2336163600,140832712250,62727409,710016038860,8555232051]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r87,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r65,lp7f584fe010r106],[4,6174208436,4024174640,4471961004,17486830156,12217708432,34220928204,40,17235918920,34346383022,42590942048,14126135245,467232720,28166542450,22600395472,1723591892]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r87,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r126,lp7f584fe010r109],[20,30871042180,20120873200,22359805020,229630481870,59357211840,61088542160,171104641020,200,171731915110,299134304840,70630676225,2336163600,140832712250,2585387838,6032571622]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r87,lp7f584fe010r59,lp7f584fe010r88,lp7f584fe010r61,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r123,lp7f584fe010r101],[40,61742084360,40241746400,44719610040,1202750695860,798114795040,120922536140,400,173613737380,343463830220,1110327984560,141261352450,4672327200,281665424500,62727409,17173191511]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r87,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r126,lp7f584fe010r116],[20,30871042180,20120873200,22359805020,229630481870,59357211840,61088542160,171104641020,200,171731915110,299134304840,70630676225,2336163600,140832712250,2585387838,6032571622]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r67,lp7f584fe010r107,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r97,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r64,lp7f584fe010r126,lp7f584fe010r65,lp7f584fe010r117,lp7f584fe010r100],[380,586549801420,382296590800,424836295380,2110712767980,5572352781460,3800,3262906387090,3980700870880,1341982848275,44387108400,2675821532750,1090643728,3438597118240,27108431002,1160682301040]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r73,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r126,lp7f584fe010r75,lp7f584fe010r124,lp7f584fe010r77,lp7f584fe010r78,lp7f584fe010r125,lp7f584fe010r112],[100,154355210900,100604366000,111799025100,1798474528120,1000,154496014300,353153381125,11680818000,27883654432,3304122557360,2103917238920,1717319151100,1020571300740,4759234825580,15206142868]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r73,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r126,lp7f584fe010r75,lp7f584fe010r124,lp7f584fe010r77,lp7f584fe010r78,lp7f584fe010r125,lp7f584fe010r114],[60,92613126540,60362619600,67079415060,714137288040,600,92697608580,211892028675,7008490800,10647735512,1799999820000,897402914520,1030391490660,642755066180,2308119752100,15206142868]⟩]
private theorem lp7f584fe010k10:FQ.allOk 16 lp7f584fe010c10=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c11:List FQ.C:=[⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r73,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r126,lp7f584fe010r75,lp7f584fe010r124,lp7f584fe010r77,lp7f584fe010r78,lp7f584fe010r125,lp7f584fe010r116],[100,154355210900,100604366000,111799025100,1190228813400,1000,154496014300,353153381125,11680818000,27883654432,2999999700000,1495671524200,1717319151100,1020571300740,3846866253500,15206142868]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r73,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r126,lp7f584fe010r75,lp7f584fe010r124,lp7f584fe010r77,lp7f584fe010r78,lp7f584fe010r125,lp7f584fe010r117],[180,277839379620,181087858800,201238245180,1990350435440,1800,278092825740,635676086025,21025472400,31943206536,5399999460000,2540147314880,3091174471980,1776203769860,6620236398940,7603071434]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r73,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r126,lp7f584fe010r75,lp7f584fe010r124,lp7f584fe010r77,lp7f584fe010r78,lp7f584fe010r125,lp7f584fe010r118],[200,308710421800,201208732000,223598050200,2380457626800,2000,308992028600,706306762250,23361636000,40561165996,5999999400000,2991343048400,3434638302200,2117173315820,7693732507000,3801535717]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r127,lp7f584fe010r59,lp7f584fe010r103,lp7f584fe010r122,lp7f584fe010r92,lp7f584fe010r97,lp7f584fe010r128,lp7f584fe010r98,lp7f584fe010r93,lp7f584fe010r94,lp7f584fe010r65,lp7f584fe010r129],[16,24696833744,16096698560,17887844016,34088500537,160,7608894564,46183078052,83394790202,139161508930,4419596887,346572883216,64577060148,1868930880,34887353736,6179840572]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r57,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r59,lp7f584fe010r103,lp7f584fe010r61,lp7f584fe010r91,lp7f584fe010r71,lp7f584fe010r63,lp7f584fe010r64,lp7f584fe010r65,lp7f584fe010r130,lp7f584fe010r108],[4,6174208436,4024174640,4471961004,40463873732,15346041944,15346041944,40,3447183784,34346383022,32900811136,32254206943,467232720,28166542450,25715009088,150841697056,77144440420]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r57,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r71,lp7f584fe010r63,lp7f584fe010r64,lp7f584fe010r65,lp7f584fe010r130,lp7f584fe010r108,lp7f584fe010r113],[4,6174208436,4024174640,4471961004,68193909192,22254129408,8451674376,8451674376,40,34346383022,32254206943,467232720,28166542450,86193290496,205996637600,77144440420,1723591892]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r57,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r71,lp7f584fe010r63,lp7f584fe010r64,lp7f584fe010r65,lp7f584fe010r130,lp7f584fe010r108,lp7f584fe010r120],[12,18522625308,12072523920,13415883012,204581727576,15054631464,42590942048,42590942048,120,103039149066,126925478939,1401698160,84499627350,189636195808,704169507400,145253726660,5170775676]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r57,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r59,lp7f584fe010r61,lp7f584fe010r91,lp7f584fe010r71,lp7f584fe010r63,lp7f584fe010r64,lp7f584fe010r65,lp7f584fe010r130,lp7f584fe010r108,lp7f584fe010r126],[12,18522625308,12072523920,13415883012,167928602280,59826860968,59826860968,120,103039149066,36653125296,131234458669,1401698160,84499627350,84039394832,686933588480,162489645580,5170775676]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r57,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r85,lp7f584fe010r71,lp7f584fe010r63,lp7f584fe010r65,lp7f584fe010r129,lp7f584fe010r131,lp7f584fe010r132,lp7f584fe010r133,lp7f584fe010r134],[4,6174208436,4024174640,4471961004,59575949732,70514702384,40,214950131248,13030824247,467232720,119999988000,3447183784,180729203044,17235918920,7608894564,250909636]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r57,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r60,lp7f584fe010r85,lp7f584fe010r71,lp7f584fe010r63,lp7f584fe010r65,lp7f584fe010r129,lp7f584fe010r131,lp7f584fe010r132,lp7f584fe010r135],[4,6174208436,4024174640,4471961004,69087067937,93341386076,40,1902223641,100816712788,3519706042,467232720,119999988000,1544960143,47573548174,7724800715,37793563184]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r57,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r60,lp7f584fe010r84,lp7f584fe010r62,lp7f584fe010r63,lp7f584fe010r65,lp7f584fe010r129,lp7f584fe010r132,lp7f584fe010r68,lp7f584fe010r79],[4,6174208436,4024174640,4471961004,17214680585,107420210244,40,1902223641,53243164614,86737888620,467232720,119999988000,1544960143,7724800715,51872387352,100816712788]⟩,⟨[lp7f584fe010r136,lp7f584fe010r137,lp7f584fe010r138,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r90,lp7f584fe010r140,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r143,lp7f584fe010r144,lp7f584fe010r145,lp7f584fe010r146],[2,2012087320,2235980502,84166281915,1095310805,1095310805,20,1723591892,3089920286,28166542450,3087104218,10905874457,27452208330,29583551411,5858142416,773619689,233616360]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r147,lp7f584fe010r142,lp7f584fe010r148,lp7f584fe010r149,lp7f584fe010r150,lp7f584fe010r151,lp7f584fe010r152,lp7f584fe010r153],[6,9261312654,30718199148,159635546607,3285932415,3285932415,60,5170775676,9269760858,42249813675,34063998594,773619689,64848887495,65294343516,6036261960,6707941506,700849080]⟩]
private theorem lp7f584fe010k11:FQ.allOk 16 lp7f584fe010c11=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c12:List FQ.C:=[⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r4,lp7f584fe010r59,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r154,lp7f584fe010r89,lp7f584fe010r122,lp7f584fe010r155,lp7f584fe010r92,lp7f584fe010r97,lp7f584fe010r156,lp7f584fe010r139,lp7f584fe010r157,lp7f584fe010r158],[1,1543552109,23767257885,10,861795946,1544960143,200,12970222048,4202968663,200,12970222448,2029776052,-1095310805,1006043660,1117990251,116808180]⟩,⟨[lp7f584fe010r53,lp7f584fe010r54,lp7f584fe010r55,lp7f584fe010r56,lp7f584fe010r39,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r59,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r159,lp7f584fe010r63,lp7f584fe010r64,lp7f584fe010r68,lp7f584fe010r69,lp7f584fe010r96,lp7f584fe010r160,lp7f584fe010r72],[4,6174208436,4024174640,4471961004,40000028000,40000004000,40000004000,40,3447183784,34346383022,80000006400,467232720,28166542450,76811868652,6234870325,80000006400,80000006400,191880914192]⟩,⟨[lp7f584fe010r136,lp7f584fe010r137,lp7f584fe010r138,lp7f584fe010r87,lp7f584fe010r161,lp7f584fe010r139,lp7f584fe010r162,lp7f584fe010r61,lp7f584fe010r90,lp7f584fe010r163,lp7f584fe010r140,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r164,lp7f584fe010r165,lp7f584fe010r64,lp7f584fe010r166],[8,8048349280,8943922008,120307766881,117160480568,80,4620634901,54271941196,24074675661,4620634901,12348416872,72145970472,90996898557,757910889,934465440,60102121388,73428339144]⟩,⟨[lp7f584fe010r136,lp7f584fe010r137,lp7f584fe010r138,lp7f584fe010r4,lp7f584fe010r167,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r163,lp7f584fe010r140,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r71,lp7f584fe010r165,lp7f584fe010r64,lp7f584fe010r168],[4,4024174640,4471961004,112229559152,33972403864,16986194892,16986194892,40,3447183784,21045768116,8867076604,6174208436,48323607028,43188131828,2258226721,467232720,14865927544,42839480468]⟩,⟨[lp7f584fe010r136,lp7f584fe010r137,lp7f584fe010r138,lp7f584fe010r87,lp7f584fe010r167,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r162,lp7f584fe010r163,lp7f584fe010r85,lp7f584fe010r140,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r165,lp7f584fe010r65,lp7f584fe010r169,lp7f584fe010r166],[108,108652715280,120742947108,545454814956,53424027191,1080,16615449429,67188751881,60113528980,1581666487668,166703627772,1792514361492,1279617115527,12615283440,1354814216537,9269760858,1400554458504]⟩,⟨[lp7f584fe010r136,lp7f584fe010r137,lp7f584fe010r138,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r167,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r163,lp7f584fe010r140,lp7f584fe010r141,lp7f584fe010r71,lp7f584fe010r165,lp7f584fe010r170,lp7f584fe010r65,lp7f584fe010r168],[12,12072523920,13415883012,129564395484,207124281972,59825675360,50958584676,50958584676,120,10341551352,68692766044,18522625308,144970821084,6774680163,1401698160,18539521716,87472859252,128518441404]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r4,lp7f584fe010r87,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r90,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r148,lp7f584fe010r157,lp7f584fe010r171,lp7f584fe010r172,lp7f584fe010r173,lp7f584fe010r174],[6,9261312654,139984806752,14479948492,3285932415,3285932415,60,5170775676,9269760858,84499627350,148903058824,64782197742,773619689,6036261960,6707941506,53549350585,700849080,53549350585]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r4,lp7f584fe010r87,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r90,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r148,lp7f584fe010r175,lp7f584fe010r176,lp7f584fe010r158,lp7f584fe010r177,lp7f584fe010r174],[6,9261312654,139984806752,14479948492,3285932415,3285932415,60,5170775676,9269760858,84499627350,148903058824,64782197742,773619689,53549350585,6036261960,6707941506,700849080,53549350585]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r4,lp7f584fe010r87,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r90,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r148,lp7f584fe010r178,lp7f584fe010r176,lp7f584fe010r179,lp7f584fe010r180,lp7f584fe010r174],[6,9261312654,139984806752,14479948492,3285932415,3285932415,60,5170775676,9269760858,84499627350,148903058824,64782197742,773619689,53549350585,6036261960,6707941506,700849080,53549350585]⟩,⟨[lp7f584fe010r136,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r61,lp7f584fe010r90,lp7f584fe010r140,lp7f584fe010r142,lp7f584fe010r148,lp7f584fe010r181,lp7f584fe010r182,lp7f584fe010r183,lp7f584fe010r184,lp7f584fe010r174,lp7f584fe010r185],[6,125504858260,3285932415,3285932415,60,5170775676,7239974246,2029786612,98979575842,9261312654,64782197742,773619689,6036261960,6707941506,8960764602,700849080,53549350585,37300901719]⟩,⟨[lp7f584fe010r136,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r147,lp7f584fe010r142,lp7f584fe010r148,lp7f584fe010r149,lp7f584fe010r182,lp7f584fe010r183,lp7f584fe010r184,lp7f584fe010r186,lp7f584fe010r187,lp7f584fe010r188],[6,30718199148,159635546607,3285932415,3285932415,60,5170775676,9269760858,42249813675,34063998594,773619689,64848887495,6707941506,8960764602,700849080,6036261960,10212186906,-9261312654]⟩,⟨[lp7f584fe010r136,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r147,lp7f584fe010r142,lp7f584fe010r148,lp7f584fe010r149,lp7f584fe010r182,lp7f584fe010r184,lp7f584fe010r186,lp7f584fe010r187,lp7f584fe010r189,lp7f584fe010r190],[6,30718199148,159635546607,3285932415,3285932415,60,5170775676,9269760858,42249813675,34063998594,773619689,64848887495,6707941506,700849080,6036261960,10212186906,-5873660384,3087104218]⟩,⟨[lp7f584fe010r136,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r61,lp7f584fe010r147,lp7f584fe010r140,lp7f584fe010r142,lp7f584fe010r148,lp7f584fe010r149,lp7f584fe010r182,lp7f584fe010r184,lp7f584fe010r174,lp7f584fe010r186,lp7f584fe010r187,lp7f584fe010r191],[6,174994646181,3285932415,3285932415,60,5170775676,9269760858,42249813675,300548052,64782197742,773619689,49489787921,6707941506,700849080,7679549787,6036261960,2532637119,8960764602]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r138,lp7f584fe010r39,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r89,lp7f584fe010r163,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r192,lp7f584fe010r193,lp7f584fe010r194,lp7f584fe010r157,lp7f584fe010r195],[12,18522625308,13415883012,606950227776,163188143828,163188143828,120,10341551352,18539521716,347821364808,184633220980,238677754928,129564395484,280573897880,-184633220980,78308139499,12072523920,1401698160]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r137,lp7f584fe010r138,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r89,lp7f584fe010r163,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r193,lp7f584fe010r196,lp7f584fe010r197],[4,6174208436,4024174640,4471961004,33972403864,78257155288,16986194892,16986194892,40,3447183784,6179840572,59825675360,42839480468,42149398592,9215727964,-42839480468,7397786641,467232720]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r89,lp7f584fe010r163,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r193,lp7f584fe010r198,lp7f584fe010r157,lp7f584fe010r171,lp7f584fe010r177],[4,6174208436,33972403864,78257155288,16986194892,16986194892,40,3447183784,6179840572,59825675360,42839480468,42149398592,9215727964,-42839480468,7397786641,4024174640,4471961004,467232720]⟩]
private theorem lp7f584fe010k12:FQ.allOk 17 lp7f584fe010c12=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c13:List FQ.C:=[⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r137,lp7f584fe010r39,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r89,lp7f584fe010r163,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r193,lp7f584fe010r199,lp7f584fe010r158,lp7f584fe010r200,lp7f584fe010r201],[12,18522625308,12072523920,887524125656,163188143828,163188143828,120,10341551352,18539521716,1189543058448,465207118860,799825550688,129564395484,-465207118860,78308139499,13415883012,1401698160,561147795760]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r137,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r193,lp7f584fe010r150,lp7f584fe010r199,lp7f584fe010r158,lp7f584fe010r200,lp7f584fe010r202,lp7f584fe010r65,lp7f584fe010r77,lp7f584fe010r203],[4,6174208436,4024174640,43188131828,120000012000,40,3447183784,6179840572,8119104208,59767770760,-1095310805,4471961004,467232720,84930974460,119999988000,68692766044,8119104208]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r137,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r141,lp7f584fe010r193,lp7f584fe010r199,lp7f584fe010r158,lp7f584fe010r200,lp7f584fe010r65,lp7f584fe010r77,lp7f584fe010r204],[4,6174208436,4024174640,43188131828,69041427324,16986194892,16986194892,40,3447183784,6179840572,42149398592,-42839480468,7397786641,4471961004,467232720,52055208432,68692766044,42839480468]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r137,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r84,lp7f584fe010r141,lp7f584fe010r193,lp7f584fe010r199,lp7f584fe010r158,lp7f584fe010r200,lp7f584fe010r65,lp7f584fe010r170,lp7f584fe010r205],[4,6174208436,4024174640,43188131828,69041427324,16986194892,16986194892,40,3447183784,68692766044,42149398592,-42839480468,7397786641,4471961004,467232720,52055208432,6179840572,42839480468]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r137,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r193,lp7f584fe010r199,lp7f584fe010r158,lp7f584fe010r200,lp7f584fe010r75,lp7f584fe010r206,lp7f584fe010r77],[4,6174208436,4024174640,112229559152,16986194892,16986194892,40,3447183784,6179840572,42149398592,43188131828,-42839480468,7397786641,4471961004,467232720,8867076604,-42839480468,68692766044]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r138,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r139,lp7f584fe010r162,lp7f584fe010r163,lp7f584fe010r142,lp7f584fe010r207,lp7f584fe010r193,lp7f584fe010r208,lp7f584fe010r150,lp7f584fe010r209,lp7f584fe010r157,lp7f584fe010r210,lp7f584fe010r211],[12,18522625308,13415883012,136828779644,149712725307,120,5706670923,53243164614,139437508314,117820819406,329100366672,41829822768,317506142752,-61048078551,12072523920,1401698160,4634880429]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r138,lp7f584fe010r57,lp7f584fe010r167,lp7f584fe010r139,lp7f584fe010r61,lp7f584fe010r141,lp7f584fe010r207,lp7f584fe010r193,lp7f584fe010r208,lp7f584fe010r209,lp7f584fe010r157,lp7f584fe010r210,lp7f584fe010r64,lp7f584fe010r212,lp7f584fe010r213],[4,6174208436,4471961004,111880909712,111880907792,40,34346383022,120232243240,30000005000,-21880892792,29999997000,-1095310805,4024174640,467232720,28166542450,185069046540,3447183784]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r138,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r139,lp7f584fe010r61,lp7f584fe010r193,lp7f584fe010r150,lp7f584fe010r209,lp7f584fe010r157,lp7f584fe010r210,lp7f584fe010r64,lp7f584fe010r214,lp7f584fe010r215,lp7f584fe010r216,lp7f584fe010r65],[4,6174208436,4471961004,77409060032,47609152536,40,34346383022,47149349404,137828261152,-18331229725,4024174640,467232720,28166542450,29913430484,1723591892,64134358688,119999988000]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r138,lp7f584fe010r4,lp7f584fe010r139,lp7f584fe010r73,lp7f584fe010r142,lp7f584fe010r193,lp7f584fe010r150,lp7f584fe010r209,lp7f584fe010r157,lp7f584fe010r210,lp7f584fe010r215,lp7f584fe010r216,lp7f584fe010r75,lp7f584fe010r206,lp7f584fe010r77],[4,6174208436,4471961004,244671934504,40,6179840572,197062781968,77062779888,197655122120,-18331229725,4024174640,467232720,1723591892,153874650140,-77062793968,59826860968,68692766044]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r138,lp7f584fe010r57,lp7f584fe010r139,lp7f584fe010r61,lp7f584fe010r207,lp7f584fe010r193,lp7f584fe010r217,lp7f584fe010r150,lp7f584fe010r209,lp7f584fe010r157,lp7f584fe010r210,lp7f584fe010r64,lp7f584fe010r218,lp7f584fe010r219,lp7f584fe010r65],[12,18522625308,13415883012,3224873216,120,103039149066,127515988468,330840208644,752728908,285216066080,-54993689175,12072523920,1401698160,84499627350,18326562648,5170775676,481742040168]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r138,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r139,lp7f584fe010r61,lp7f584fe010r142,lp7f584fe010r207,lp7f584fe010r193,lp7f584fe010r150,lp7f584fe010r209,lp7f584fe010r157,lp7f584fe010r210,lp7f584fe010r64,lp7f584fe010r220,lp7f584fe010r221],[12,18522625308,13415883012,256404554312,295640784600,120,103039149066,655640748600,266156068736,747513178356,560990768800,-106701445935,12072523920,1401698160,84499627350,102662784612,10341551352]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r137,lp7f584fe010r138,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r139,lp7f584fe010r162,lp7f584fe010r163,lp7f584fe010r142,lp7f584fe010r207,lp7f584fe010r193,lp7f584fe010r208,lp7f584fe010r150,lp7f584fe010r222,lp7f584fe010r223,lp7f584fe010r169],[108,166703627772,108652715280,120742947108,306237174206,622409654562,1080,83804201310,587335691536,1596164483362,606169092612,1361324591900,419727288916,1473270996640,289879402935,12615283440,9269760858]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r137,lp7f584fe010r138,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r39,lp7f584fe010r139,lp7f584fe010r61,lp7f584fe010r193,lp7f584fe010r208,lp7f584fe010r150,lp7f584fe010r222,lp7f584fe010r223,lp7f584fe010r64,lp7f584fe010r214,lp7f584fe010r215],[12,18522625308,12072523920,13415883012,103958462720,14558740232,153074905504,120,103039149066,77313689524,128268717376,285216066080,54993689175,1401698160,84499627350,25605932764,5170775676]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r137,lp7f584fe010r138,lp7f584fe010r4,lp7f584fe010r139,lp7f584fe010r61,lp7f584fe010r90,lp7f584fe010r142,lp7f584fe010r193,lp7f584fe010r208,lp7f584fe010r217,lp7f584fe010r150,lp7f584fe010r222,lp7f584fe010r223,lp7f584fe010r64,lp7f584fe010r219],[12,18522625308,12072523920,13415883012,15101689432,120,24724806138,156628685856,51754814728,-51707756760,63757994234,64510723142,285216066080,54993689175,1401698160,6185284422,5170775676]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r137,lp7f584fe010r138,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r139,lp7f584fe010r61,lp7f584fe010r142,lp7f584fe010r207,lp7f584fe010r193,lp7f584fe010r150,lp7f584fe010r222,lp7f584fe010r223,lp7f584fe010r64,lp7f584fe010r220,lp7f584fe010r221],[12,18522625308,12072523920,13415883012,256404554312,295640784600,120,103039149066,655640748600,266156068736,747513178356,560990768800,106701445935,1401698160,84499627350,102662784612,10341551352]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r137,lp7f584fe010r138,lp7f584fe010r67,lp7f584fe010r39,lp7f584fe010r139,lp7f584fe010r162,lp7f584fe010r61,lp7f584fe010r163,lp7f584fe010r142,lp7f584fe010r207,lp7f584fe010r193,lp7f584fe010r208,lp7f584fe010r150,lp7f584fe010r146,lp7f584fe010r224],[12,18522625308,12072523920,13415883012,25443240784,142284741720,120,10341551352,18539521716,56333084900,155035518308,40572812256,75726903220,72729025628,119751244448,1401698160,23969035119]⟩]
private theorem lp7f584fe010k13:FQ.allOk 17 lp7f584fe010c13=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c14:List FQ.C:=[⟨[lp7f584fe010r136,lp7f584fe010r137,lp7f584fe010r138,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r89,lp7f584fe010r163,lp7f584fe010r207,lp7f584fe010r193,lp7f584fe010r208,lp7f584fe010r225,lp7f584fe010r188,lp7f584fe010r226],[42,42253833720,46955590542,469242938812,916305458232,23001526905,23001526905,420,36195429732,64888326006,54058177290,258444073584,15767554618,-211141409730,227387423199,-93121821898,-64829188578,4905943560]⟩,⟨[lp7f584fe010r136,lp7f584fe010r137,lp7f584fe010r138,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r89,lp7f584fe010r163,lp7f584fe010r207,lp7f584fe010r193,lp7f584fe010r208,lp7f584fe010r189,lp7f584fe010r190,lp7f584fe010r226],[42,42253833720,46955590542,469242938812,916305458232,23001526905,23001526905,420,36195429732,64888326006,54058177290,258444073584,15767554618,-211141409730,227387423199,-71512092372,21609729526,4905943560]⟩,⟨[lp7f584fe010r136,lp7f584fe010r137,lp7f584fe010r138,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r39,lp7f584fe010r167,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r163,lp7f584fe010r193,lp7f584fe010r208,lp7f584fe010r227,lp7f584fe010r191,lp7f584fe010r226],[6,6036261960,6707941506,64782197742,133153287550,15445863502,321691116,3285932415,3285932415,60,5170775676,9269760858,34346383022,-34668074138,36988933205,4041804760,9261312654,700849080]⟩]
private theorem lp7f584fe010k14:FQ.allOk 17 lp7f584fe010c14=true:=by decide +kernel
@[reducible] private noncomputable def lp7f584fe010c15:List FQ.C:=[⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r89,lp7f584fe010r163,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r148,lp7f584fe010r157,lp7f584fe010r171,lp7f584fe010r228,lp7f584fe010r173,lp7f584fe010r229],[4,6174208436,33972403864,78257155288,2190621610,2190621610,40,3447183784,6179840572,59825675360,42839480468,42149398592,9215727964,14795573282,4024174640,4471961004,10709870117,467232720,10709870117]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r89,lp7f584fe010r163,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r148,lp7f584fe010r230,lp7f584fe010r176,lp7f584fe010r158,lp7f584fe010r177,lp7f584fe010r229],[4,6174208436,33972403864,78257155288,2190621610,2190621610,40,3447183784,6179840572,59825675360,42839480468,42149398592,9215727964,14795573282,10709870117,4024174640,4471961004,467232720,10709870117]⟩,⟨[lp7f584fe010r136,lp7f584fe010r54,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r89,lp7f584fe010r163,lp7f584fe010r141,lp7f584fe010r142,lp7f584fe010r148,lp7f584fe010r231,lp7f584fe010r176,lp7f584fe010r179,lp7f584fe010r180,lp7f584fe010r229],[4,6174208436,33972403864,78257155288,2190621610,2190621610,40,3447183784,6179840572,59825675360,42839480468,42149398592,9215727964,14795573282,10709870117,4024174640,4471961004,467232720,10709870117]⟩,⟨[lp7f584fe010r136,lp7f584fe010r67,lp7f584fe010r4,lp7f584fe010r14,lp7f584fe010r58,lp7f584fe010r139,lp7f584fe010r60,lp7f584fe010r73,lp7f584fe010r89,lp7f584fe010r163,lp7f584fe010r140,lp7f584fe010r142,lp7f584fe010r148,lp7f584fe010r171,lp7f584fe010r232,lp7f584fe010r233,lp7f584fe010r183,lp7f584fe010r234,lp7f584fe010r229],[4,33972403864,78257155288,2190621610,2190621610,40,3447183784,6179840572,59825675360,42839480468,6174208436,9215727964,14795573282,122429127,4024174640,4349531877,48323607028,467232720,10709870117]⟩]
private theorem lp7f584fe010k15:FQ.allOk 18 lp7f584fe010c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x162y0r3:Rules53 .f 128 ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 0 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 h.oddLimit un ue yn ezr erz t0 l0 x0 y0
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (FQ.f8 lp7f584fe010k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d1x0)
    ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d1x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.limit h.pay.pole.1 un uv ez ezr t0 y0 d1x0 d2x1
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ezr erz hz.hw t0 y0 d2x3 d3x0
      ·rcases step53 r (21) with d4x0|d4x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz t0 y0 d0x0 d3x0 d5x0
        ·exact False.elim (FQ.f2 lp7f584fe010k1 0 h.q.he.1 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.pay.floor ut ez erz hz.hw t0 y0 d0x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d0x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d3x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz t0 y0 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit h.pay.pole.1 ut ez ezr erz hz.hw t0 y0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz t0 y0 d0x0 d2x2 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit h.pay.pole.1 ut ez ezr erz hz.hw t0 y0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit h.pay.pole.1 ut ez ezr erz hz.hw t0 y0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.cz ut ezr erz t0 y0 d0x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw t0 y0 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez ezr erz t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz t0 y0 d0x0 d2x2 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez ezr erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz t0 y0 d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut av ezr erz t0 y0 d0x0 d2x3 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz t0 y0 d0x0 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw t0 y0 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez ezr erz t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz t0 y0 d0x0 d2x2 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez ezr erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz t0 y0 d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz t0 y0 d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz t0 y0 d0x0 d2x2 d2x3
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d0x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit ut hz.hw t0 y0 d0x0 d2x3 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit re ut hz.hw t0 y0 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d0x0 d2x3 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit re ut hz.hw t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ue erz hz.hw t0 y0 d0x0 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit ut hz.hw t0 y0 d0x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz t0 y0 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d0x0 d2x3 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d0x0 d2x3 d3x0 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut erz t0 y0 d0x0 d2x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit ut hz.hw t0 y0 d0x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz t0 y0 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d0x0 d2x3 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 t0 y0 d2x3 d3x0 d3x1 d3x5 ve vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 t0 y0 d2x3 d3x0 d3x1 d3x5 ve vr d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 t0 y0 d2x3 d3x0 d3x1 d3x5 ve vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 t0 y0 d2x3 d3x0 d3x1 d3x5 ve vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 t0 y0 d2x3 d3x0 d3x1 d3x5 ve vr d4x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d0x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit ut hz.hw t0 y0 d0x0 d2x3 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d0x0 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit re ut hz.hw t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ue erz hz.hw t0 y0 d0x0 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz t0 y0 d0x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz t0 y0 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d0x0 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d0x0 d2x3 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut erz t0 y0 d0x0 d2x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit ut hz.hw t0 y0 d0x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz t0 y0 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d0x0 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp7f584fe010k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 t0 y0 d2x3 d3x0 d3x1 d3x5 ve vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 t0 y0 d2x3 d3x0 d3x1 d3x5 ve vr d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 t0 y0 d2x3 d3x0 d3x1 d3x5 ve vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 t0 y0 d2x3 d3x0 d3x1 d3x5 ve vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 t0 y0 d2x3 d3x0 d3x1 d3x5 ve vr d4x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp7f584fe010k0 1 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.ha h.cz h.pay.floor ue ezr erz az hz.hw t0 y0 d0x1 d1x1
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp7f584fe010k4 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7f584fe010k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut kwz y0 d0x0 d3x0 d4x0
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exact False.elim (FQ.f1 lp7f584fe010k0 0 d0x0 d5x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7f584fe010k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz h.pay.pos ut y0 d0x0 d2x0 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ay y0 d0x0 d2x0 d4x0 d5x1 d6x0 d7x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7f584fe010k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz h.pay.pos ut y0 d0x0 d2x0 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7f584fe010k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut tf y0 d0x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.floor ut ez tf y0 d0x0 d3x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d3x0 d5x1 d5x2 d5x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.floor ut ez tf y0 d0x0 d3x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d3x0 d5x1 d5x2 d5x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz ut ez tf y0 d0x0 d3x0 d5x1 d5x2 d5x3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 lp7f584fe010k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos h.pay.pole.1 tf y0 d1x0 d3x0 d3x3 d3x5 ve
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact False.elim (FQ.f5 lp7f584fe010k3 0 h.q.he.2 h.q.hv.1 tf d1x1 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7f584fe010k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7f584fe010k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d2x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (16) with d4x0|d4x0
       ·exact False.elim (FQ.f5 lp7f584fe010k3 1 tf d1x1 d3x0 ve d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7f584fe010k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos h.pay.pole.1 kz y0 d1x1 d3x0 d3x5 ve d4x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp7f584fe010k0 1 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp7f584fe010k4 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp7f584fe010k1 1 d0x0 d2x0 d4x0)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7f584fe010k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos kwz y0 d0x1 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7f584fe010k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos y0 d0x1 d2x0 d3x0 d4x0 d5x0
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp7f584fe010k4 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases step53 T (10) with d4x0|d4x0
       ·rcases step53 r (33) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz uk tf y0 d0x1 d1x1 d2x0 d2x2 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos uk tf y0 d0x1 d1x1 d2x0 d2x2 d5x0
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases splitGap53 h.modT (by decide) (2) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lp7f584fe010k1 2 um d4x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7f584fe010k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos um uk y0 d0x1 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos um kwz y0 d0x1 d1x1 d2x2 d3x0 d5x0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 2 ζ h.q.hL h.q.hX h.q.hv.2 h.q.hK h.cz h.pay.floor ut uv av cm hg ie lf z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 3 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg ie z0x0 z0x1 d0x0 d1x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 4 ζ h.q.hL h.q.hX h.q.hv.2 h.q.ha h.cz h.pay.pos h.pay.floor av uk cm hg ie z0x1 d0x1 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k11 11 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her hw z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7f584fe010k15 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 6 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7f584fe010k15 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 7 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7f584fe010k15 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 8 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7f584fe010k11 12 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut ur ie hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7f584fe010k15 3 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hs hX lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 9 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm ie hs lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp7f584fe010k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 10 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut ur ie hs rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 11 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut ur ie hs rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 12 ζ h.q.hi h.b0 h.so h.cz h.pay.pos ut ur cm ie hs rv xmu y d0x0 d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f8 lp7f584fe010k5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp7f584fe010k5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 13 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k12 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 0 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d1x0 d1x1 d1x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp7f584fe010k0 1 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·rcases step53 p (373) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp7f584fe010k6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut hg lm high.eq high.w2 wax0 wax1 wax2 d0x0 d1x0 d2x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 8 ζ h.q.hc h.q.hX h.q.hi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 9 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact False.elim (FQ.f6 lp7f584fe010k4 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz ut uv ie high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k13 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k14 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k14 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp7f584fe010k14 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x162y0r3

section ProofsLocalPay72PriceProofF12863x330
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp38e1cb004ar0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp38e1cb004ar1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp38e1cb004ar2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lp38e1cb004ar3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lp38e1cb004ar4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp38e1cb004ar5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp38e1cb004ar6:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def lp38e1cb004ar7:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def lp38e1cb004ar8:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp38e1cb004ar9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp38e1cb004ar10:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def lp38e1cb004ar11:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 3))
private noncomputable def lp38e1cb004ar12:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp38e1cb004ar13:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp38e1cb004ar14:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp38e1cb004ar15:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp38e1cb004ar16:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp38e1cb004ar17:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lp38e1cb004ar18:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lp38e1cb004ar19:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lp38e1cb004ar20:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp38e1cb004ar21:FQ.R:=.le (.v 3) (.k 170)
private noncomputable def lp38e1cb004ar22:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp38e1cb004ar23:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp38e1cb004ar24:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 256))
private noncomputable def lp38e1cb004ar25:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 31))
private noncomputable def lp38e1cb004ar26:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp38e1cb004ar27:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp38e1cb004ar28:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp38e1cb004ar29:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lp38e1cb004ar30:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp38e1cb004ar31:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 84))
private noncomputable def lp38e1cb004ar32:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp38e1cb004ar33:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp38e1cb004ar34:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp38e1cb004ar35:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp38e1cb004ar36:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp38e1cb004ar37:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp38e1cb004ar38:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp38e1cb004ar39:FQ.R:=.le (.k 256) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp38e1cb004ar40:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp38e1cb004ar41:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp38e1cb004ar42:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp38e1cb004ar43:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp38e1cb004ar44:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lp38e1cb004ar45:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp38e1cb004ar46:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp38e1cb004ar47:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lp38e1cb004ar48:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lp38e1cb004ar49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lp38e1cb004ar50:FQ.R:=.le (.v 4) (.k 165)
private noncomputable def lp38e1cb004ar51:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lp38e1cb004ar52:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lp38e1cb004ar53:FQ.R:=.eq (.v 1) (.k 256)
private noncomputable def lp38e1cb004ar54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def lp38e1cb004ar55:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def lp38e1cb004ar56:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp38e1cb004ar57:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp38e1cb004ar58:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def lp38e1cb004ar59:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def lp38e1cb004ar60:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def lp38e1cb004ar61:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 256))
private noncomputable def lp38e1cb004ar62:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 89))
private noncomputable def lp38e1cb004ar63:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp38e1cb004ar64:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lp38e1cb004ar65:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def lp38e1cb004ar66:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp38e1cb004ar67:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp38e1cb004ar68:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lp38e1cb004ar69:FQ.R:=.le (.v 8) (.k 798)
private noncomputable def lp38e1cb004ar70:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (26843054027) (.sub (.v 0) (.v 1))) (.mul (26843054027) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (5998810647) (.v 3))) (.mul (18477094675) (.sub (.v 4) (.v 5)))) (.mul (-24475889322) (.v 6))) (.mul (-1937512249) (.sub (.v 7) (.v 5)))) (.mul (4117724255) (.v 8))) (.mul (545359751) (.v 9))) (.mul (1544891592) (.v 10))) (.mul (100) (.v 11))) (.mul (988479103) (.v 12))) (.mul (483356612) (.v 13))) (.mul (242189031) (.v 14))) (.k 0)
private noncomputable def lp38e1cb004ar71:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp38e1cb004ar72:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp38e1cb004ar73:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp38e1cb004ar74:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp38e1cb004ar75:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp38e1cb004ar76:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp38e1cb004ar77:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp38e1cb004ar78:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp38e1cb004ar79:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp38e1cb004ar80:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp38e1cb004ar81:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp38e1cb004ar82:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp38e1cb004ar83:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp38e1cb004ar84:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lp38e1cb004ar85:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def lp38e1cb004ar86:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp38e1cb004ar87:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp38e1cb004ar88:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp38e1cb004ar89:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp38e1cb004ar90:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp38e1cb004ar91:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp38e1cb004ar92:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp38e1cb004ar93:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.neg (.k 2)))
private noncomputable def lp38e1cb004ar94:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp38e1cb004ar95:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp38e1cb004ar96:FQ.R:=.le (.mul (256) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp38e1cb004ar97:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lp38e1cb004ar98:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp38e1cb004ar99:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp38e1cb004ar100:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp38e1cb004ar101:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp38e1cb004ar102:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp38e1cb004ar103:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp38e1cb004ar104:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def lp38e1cb004ar105:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp38e1cb004ar106:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp38e1cb004ar107:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp38e1cb004ar108:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp38e1cb004ar109:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp38e1cb004ar110:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp38e1cb004ar111:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp38e1cb004ar112:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp38e1cb004ar113:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp38e1cb004ar114:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp38e1cb004ar115:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp38e1cb004ar116:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp38e1cb004ar117:FQ.R:=.le (.k 256) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp38e1cb004ar118:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp38e1cb004ar119:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp38e1cb004ar120:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp38e1cb004ar121:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp38e1cb004ar122:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp38e1cb004ar123:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp38e1cb004ar124:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp38e1cb004ar125:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp38e1cb004ar126:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp38e1cb004ar127:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp38e1cb004ar128:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp38e1cb004ar129:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp38e1cb004ar130:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp38e1cb004ar131:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp38e1cb004ar132:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp38e1cb004ar133:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp38e1cb004ar134:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp38e1cb004ar135:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp38e1cb004ar136:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp38e1cb004ar137:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp38e1cb004ar138:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp38e1cb004ar139:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp38e1cb004ar140:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp38e1cb004ar141:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp38e1cb004ar142:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lp38e1cb004ar143:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp38e1cb004ar144:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp38e1cb004ar145:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp38e1cb004ar146:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp38e1cb004ar147:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp38e1cb004ar148:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp38e1cb004ar149:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lp38e1cb004ar150:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp38e1cb004ar151:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 3))
private noncomputable def lp38e1cb004ar152:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (26843054027) (.sub (.v 0) (.v 1))) (.mul (26843054027) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (5998810647) (.v 3))) (.mul (18477094675) (.sub (.v 4) (.v 5)))) (.mul (-24475889322) (.v 6))) (.mul (-1937512249) (.sub (.v 7) (.v 5)))) (.mul (4117724255) (.v 8))) (.mul (22108732617) (.v 6))) (.mul (545359751) (.v 9))) (.mul (1544891592) (.v 10))) (.mul (-12669651181) (.v 11))) (.mul (100) (.v 12))) (.mul (988479103) (.v 13))) (.mul (483356612) (.v 14))) (.mul (242189031) (.v 15))) (.k 0)
private noncomputable def lp38e1cb004ar153:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lp38e1cb004ar154:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lp38e1cb004ar155:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp38e1cb004ar156:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lp38e1cb004ar157:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lp38e1cb004ar158:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 15)
private noncomputable def lp38e1cb004ar159:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp38e1cb004ar160:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp38e1cb004ar161:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp38e1cb004ar162:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp38e1cb004ar163:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lp38e1cb004ar164:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp38e1cb004ar165:FQ.R:=.le (.mul (-15) (.k 256)) (.v 15)
private noncomputable def lp38e1cb004ar166:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp38e1cb004ar167:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp38e1cb004ar168:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lp38e1cb004ar169:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lp38e1cb004ar170:FQ.R:=.le (.mul (3) (.k 256)) (.v 14)
private noncomputable def lp38e1cb004ar171:FQ.R:=.le (.mul (30) (.k 256)) (.v 15)
private noncomputable def lp38e1cb004ar172:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lp38e1cb004ar173:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def lp38e1cb004ar174:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp38e1cb004ar175:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp38e1cb004ar176:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lp38e1cb004ar177:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp38e1cb004ar178:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp38e1cb004ar179:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp38e1cb004ar180:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp38e1cb004ar181:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def lp38e1cb004ar182:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lp38e1cb004ar183:FQ.R:=.le (.mul (-10) (.k 256)) (.v 15)
private noncomputable def lp38e1cb004ar184:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp38e1cb004ar185:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lp38e1cb004ar186:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lp38e1cb004ar187:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def lp38e1cb004ar188:FQ.R:=.le (.v 16) (.mul (3) (.k 256))
private noncomputable def lp38e1cb004ar189:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def lp38e1cb004ar190:FQ.R:=.le (.mul (6) (.k 256)) (.v 15)
private noncomputable def lp38e1cb004ar191:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lp38e1cb004ar192:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lp38e1cb004ar193:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lp38e1cb004ar194:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp38e1cb004ar195:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lp38e1cb004ar196:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp38e1cb004ar197:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp38e1cb004ar198:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp38e1cb004ar199:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lp38e1cb004ar200:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp38e1cb004ar201:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lp38e1cb004ar202:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp38e1cb004ar203:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp38e1cb004ar204:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp38e1cb004ar205:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lp38e1cb004ar206:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def lp38e1cb004ar207:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lp38e1cb004ar208:FQ.R:=.le (.mul (-13) (.k 256)) (.v 15)
private noncomputable def lp38e1cb004ar209:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lp38e1cb004ar210:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lp38e1cb004ar211:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp38e1cb004ar212:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp38e1cb004ar213:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp38e1cb004ar214:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp38e1cb004ar215:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp38e1cb004ar216:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp38e1cb004ar217:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp38e1cb004ar218:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp38e1cb004ar219:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp38e1cb004ar220:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lp38e1cb004ar221:FQ.R:=.le (.mul (-12) (.k 256)) (.v 15)
private noncomputable def lp38e1cb004ar222:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp38e1cb004ar223:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp38e1cb004ar224:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lp38e1cb004ar225:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def lp38e1cb004ar226:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lp38e1cb004ar227:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def lp38e1cb004ar228:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp38e1cb004ar229:FQ.R:=.le (.v 9) (.k 825)
private noncomputable def lp38e1cb004ar230:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lp38e1cb004ar231:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp38e1cb004ar232:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp38e1cb004ar233:FQ.R:=.le (.add (.k 825) (.k 1)) (.v 9)
private noncomputable def lp38e1cb004ar234:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp38e1cb004ar235:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp38e1cb004ar236:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp38e1cb004ar237:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp38e1cb004ar238:FQ.R:=.le (.mul (-9) (.k 256)) (.v 15)
private noncomputable def lp38e1cb004ar239:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp38e1cb004ar240:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lp38e1cb004ar241:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def lp38e1cb004ar242:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lp38e1cb004ar243:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def lp38e1cb004ar244:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp38e1cb004ar245:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def lp38e1cb004ar246:FQ.R:=.le (.v 17) (.mul (3) (.k 256))
private noncomputable def lp38e1cb004ar247:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp38e1cb004ar248:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def lp38e1cb004ar249:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lp38e1cb004ar250:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp38e1cb004ac0:List FQ.C:=[⟨[lp38e1cb004ar0,lp38e1cb004ar1],[1,1]⟩,⟨[lp38e1cb004ar1,lp38e1cb004ar0],[1,1]⟩,⟨[lp38e1cb004ar2,lp38e1cb004ar3],[1,1]⟩]
private theorem lp38e1cb004ak0:FQ.allOk 1 lp38e1cb004ac0=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac1:List FQ.C:=[⟨[lp38e1cb004ar0,lp38e1cb004ar4,lp38e1cb004ar5],[1,2,1]⟩,⟨[lp38e1cb004ar6,lp38e1cb004ar7,lp38e1cb004ar8],[2,1,1]⟩,⟨[lp38e1cb004ar9,lp38e1cb004ar10,lp38e1cb004ar11],[2,1,1]⟩]
private theorem lp38e1cb004ak1:FQ.allOk 2 lp38e1cb004ac1=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac2:List FQ.C:=[⟨[lp38e1cb004ar12,lp38e1cb004ar13],[1,1]⟩,⟨[lp38e1cb004ar9,lp38e1cb004ar14,lp38e1cb004ar4,lp38e1cb004ar15],[3,1,1,2]⟩]
private theorem lp38e1cb004ak2:FQ.allOk 3 lp38e1cb004ac2=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac3:List FQ.C:=[⟨[lp38e1cb004ar16,lp38e1cb004ar17,lp38e1cb004ar18,lp38e1cb004ar19,lp38e1cb004ar20,lp38e1cb004ar21],[2,2,-1,1,1,4]⟩]
private theorem lp38e1cb004ak3:FQ.allOk 5 lp38e1cb004ac3=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac4:List FQ.C:=[⟨[lp38e1cb004ar16,lp38e1cb004ar22,lp38e1cb004ar23,lp38e1cb004ar24,lp38e1cb004ar25],[4,4,4,1,4]⟩,⟨[lp38e1cb004ar9,lp38e1cb004ar26,lp38e1cb004ar27,lp38e1cb004ar28,lp38e1cb004ar29,lp38e1cb004ar30,lp38e1cb004ar31],[5,3,3,3,4,1,6]⟩,⟨[lp38e1cb004ar9,lp38e1cb004ar26,lp38e1cb004ar32,lp38e1cb004ar33,lp38e1cb004ar34,lp38e1cb004ar35],[2,1,1,1,-3,1]⟩]
private theorem lp38e1cb004ak4:FQ.allOk 6 lp38e1cb004ac4=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac5:List FQ.C:=[⟨[lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar27,lp38e1cb004ar28,lp38e1cb004ar36,lp38e1cb004ar37,lp38e1cb004ar38,lp38e1cb004ar39,lp38e1cb004ar40],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp38e1cb004ar16,lp38e1cb004ar41,lp38e1cb004ar42,lp38e1cb004ar28,lp38e1cb004ar43,lp38e1cb004ar44,lp38e1cb004ar45,lp38e1cb004ar46,lp38e1cb004ar47],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp38e1cb004ar16,lp38e1cb004ar41,lp38e1cb004ar42,lp38e1cb004ar28,lp38e1cb004ar43,lp38e1cb004ar44,lp38e1cb004ar45,lp38e1cb004ar46,lp38e1cb004ar48],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp38e1cb004ar16,lp38e1cb004ar41,lp38e1cb004ar42,lp38e1cb004ar28,lp38e1cb004ar43,lp38e1cb004ar44,lp38e1cb004ar46,lp38e1cb004ar49,lp38e1cb004ar50],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[lp38e1cb004ar51,lp38e1cb004ar52,lp38e1cb004ar53,lp38e1cb004ar54,lp38e1cb004ar55,lp38e1cb004ar56,lp38e1cb004ar57,lp38e1cb004ar58],[12,36,24,-9,4,4,28,36]⟩]
private theorem lp38e1cb004ak5:FQ.allOk 8 lp38e1cb004ac5=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac6:List FQ.C:=[⟨[lp38e1cb004ar9,lp38e1cb004ar26,lp38e1cb004ar42,lp38e1cb004ar28,lp38e1cb004ar29,lp38e1cb004ar59,lp38e1cb004ar60,lp38e1cb004ar61,lp38e1cb004ar62,lp38e1cb004ar56],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[lp38e1cb004ar9,lp38e1cb004ar26,lp38e1cb004ar27,lp38e1cb004ar63,lp38e1cb004ar64,lp38e1cb004ar65,lp38e1cb004ar66,lp38e1cb004ar67,lp38e1cb004ar68,lp38e1cb004ar69],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lp38e1cb004ak6:FQ.allOk 9 lp38e1cb004ac6=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac7:List FQ.C:=[⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar73,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar77,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar80,lp38e1cb004ar81,lp38e1cb004ar82,lp38e1cb004ar83],[1,4117724255,9430824309,8000,8000,100,545359751,1544891592,7063691604,9475906822,7063683604,7936298896,-5998794647,988479103,483356612,242189031]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar86,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar73,lp38e1cb004ar74,lp38e1cb004ar87,lp38e1cb004ar88,lp38e1cb004ar89,lp38e1cb004ar90,lp38e1cb004ar91,lp38e1cb004ar92,lp38e1cb004ar93],[12,49412691060,11861749236,5800279344,290371164740,31745291584,31745291584,1200,6544317012,99237494556,3339507124,230220280696,2906268372,229679290540,80698795452,23462331933]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar16,lp38e1cb004ar94,lp38e1cb004ar73,lp38e1cb004ar74,lp38e1cb004ar87,lp38e1cb004ar90,lp38e1cb004ar91,lp38e1cb004ar92,lp38e1cb004ar95,lp38e1cb004ar96,lp38e1cb004ar56],[4,16470897020,3953916412,1933426448,107372152108,64000,400,2181439004,33079164852,968756124,119999988000,26899598484,97903557288,16655112011,31745227584]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar86,lp38e1cb004ar42,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar73,lp38e1cb004ar74,lp38e1cb004ar87,lp38e1cb004ar88,lp38e1cb004ar97,lp38e1cb004ar90,lp38e1cb004ar92,lp38e1cb004ar98],[4,16470897020,3953916412,1933426448,58420341464,115290470400,48951810644,48951810644,400,2181439004,33079164852,39483215824,7820777311,968756124,26899598484,115110140348]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar86,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar73,lp38e1cb004ar74,lp38e1cb004ar88,lp38e1cb004ar89,lp38e1cb004ar90,lp38e1cb004ar91,lp38e1cb004ar99,lp38e1cb004ar100,lp38e1cb004ar93],[12,49412691060,11861749236,5800279344,290371164740,31745291584,31745291584,1200,6544317012,3339507124,230220280696,2906268372,229679290540,161397590904,18538699104,23462331933]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar73,lp38e1cb004ar74,lp38e1cb004ar90,lp38e1cb004ar91,lp38e1cb004ar99,lp38e1cb004ar95,lp38e1cb004ar100,lp38e1cb004ar96],[12,49412691060,11861749236,5800279344,63490391168,226880773572,31745291584,31745291584,1200,6544317012,2906268372,233018797664,161397590904,230220280696,18538699104,34092738241]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar73,lp38e1cb004ar74,lp38e1cb004ar101,lp38e1cb004ar90,lp38e1cb004ar91,lp38e1cb004ar102,lp38e1cb004ar95,lp38e1cb004ar103,lp38e1cb004ar104],[1,4117724255,988479103,483356612,16655112011,10187926016,100,545359751,16655128011,242189031,29999997000,115545585,7820777311,8718805115,1544891592]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar73,lp38e1cb004ar74,lp38e1cb004ar105,lp38e1cb004ar101,lp38e1cb004ar89,lp38e1cb004ar90,lp38e1cb004ar91,lp38e1cb004ar95,lp38e1cb004ar106],[1,4117724255,988479103,483356612,16655112011,10187926016,100,545359751,5513476346,7936322896,8718805115,242189031,29999997000,7820777311,1544891592]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar16,lp38e1cb004ar73,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar97,lp38e1cb004ar90,lp38e1cb004ar107,lp38e1cb004ar108,lp38e1cb004ar99,lp38e1cb004ar109,lp38e1cb004ar103],[4,16470897020,3953916412,1933426448,107372216108,400,2181439004,6179566368,7820777311,968756124,119999988000,48951810644,66158329704,97903557288,115110140348]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar16,lp38e1cb004ar73,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar110,lp38e1cb004ar97,lp38e1cb004ar90,lp38e1cb004ar107,lp38e1cb004ar99,lp38e1cb004ar109,lp38e1cb004ar111],[4,16470897020,3953916412,1933426448,75626924524,400,2181439004,6179566368,31745291584,7820777311,968756124,-9648924872,66158329704,97903557288,66158329704]⟩]
private theorem lp38e1cb004ak7:FQ.allOk 15 lp38e1cb004ac7=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac8:List FQ.C:=[⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar114,lp38e1cb004ar73,lp38e1cb004ar115,lp38e1cb004ar116,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar119],[4,16470897020,3953916412,1933426448,42534804132,4361979812,144154724096,7359601324,8361005372,400,636547412,25354706892,132077356048,14002016275,968756124,1544891592]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar114,lp38e1cb004ar73,lp38e1cb004ar120,lp38e1cb004ar116,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar121,lp38e1cb004ar119],[12,49412691060,11861749236,5800279344,144154645108,6284273352,468668762600,27071270524,1200,5650314536,67588648872,411509206032,44552238473,2906268372,636547412,4634674776]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar88,lp38e1cb004ar78,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar121,lp38e1cb004ar123],[12,49412691060,11861749236,5800279344,55835331836,19778517036,1200,193400629932,18538699104,67588648872,93936326016,133031818992,70184960381,2906268372,2181439004,226122214992]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar124,lp38e1cb004ar125],[4,16470897020,3953916412,1933426448,4738501926,8002315400,52562545368,44343939664,400,33079164852,97188461704,8187200551,968756124,26899598484,1090719502,10907195020]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar42,lp38e1cb004ar126,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar127],[4,16470897020,3953916412,1933426448,53820879516,55467424988,2904879620,22529549624,400,10907195020,33079164852,97188461704,8187200551,968756124,26899598484,1090719502]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar128,lp38e1cb004ar129],[4,16470897020,3953916412,1933426448,10363956456,29816769440,400,13812074640,15647115008,17432049844,47749922384,8187200551,968756124,9467548640,145243981,945475521]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar42,lp38e1cb004ar126,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar130,lp38e1cb004ar131],[4,16470897020,3953916412,1933426448,21099294456,11838644908,2904879620,27983147134,400,33079164852,64466876644,8187200551,968756124,26899598484,16360792530,1090719502]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar42,lp38e1cb004ar126,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar132],[12,49412691060,11861749236,5800279344,109072142200,236136402588,8714638860,1200,21814390040,18538699104,67588648872,133031818992,160679044872,24561601653,2906268372,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar42,lp38e1cb004ar126,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar133],[24,98825382120,23723498472,11600558688,261773064480,559530365336,17429277720,2400,21814390040,37077398208,135177297744,266063637984,364986869824,49123203306,5812536744,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar79,lp38e1cb004ar134,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar135,lp38e1cb004ar125],[4,16470897020,3953916412,1933426448,27539606832,8002315400,44343939664,400,33079164852,70907189020,26281272684,8187200551,968756124,26899598484,1090719502,10907195020]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar126,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar79,lp38e1cb004ar134,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar127],[4,16470897020,3953916412,1933426448,26087167022,2904879620,22529549624,400,10907195020,33079164852,69454749210,27733712494,8187200551,968756124,26899598484,1090719502]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar136,lp38e1cb004ar128,lp38e1cb004ar129],[4,16470897020,3953916412,1933426448,34998747668,400,13812074640,20829093236,12250071616,47749922384,8187200551,968756124,14649526868,5181978228,145243981,945475521]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar73,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar134,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar130,lp38e1cb004ar137,lp38e1cb004ar131],[4,16470897020,3953916412,1933426448,10096432667,400,6179566368,4332362664,35245346184,24754647816,36807349208,8187200551,968756124,12003473100,145243981,945475521]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar126,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar136,lp38e1cb004ar132],[12,49412691060,11861749236,5800279344,8714638860,118068201294,1200,21814390040,84273876858,14963617698,160679044872,24561601653,2906268372,65735177754,8996059094,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar42,lp38e1cb004ar126,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar136,lp38e1cb004ar133],[24,98825382120,23723498472,11600558688,27403089368,17429277720,266063637984,2400,21814390040,198474989112,364986869824,49123203306,5812536744,161397590904,4290573504,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar16,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar136,lp38e1cb004ar138,lp38e1cb004ar125],[4,16470897020,3953916412,1933426448,8002315400,59718017328,400,26638852476,6440312376,53559681624,8187200551,968756124,20459286108,5181978228,1090719502,10907195020]⟩]
private theorem lp38e1cb004ak8:FQ.allOk 16 lp38e1cb004ac8=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac9:List FQ.C:=[⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar126,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar136,lp38e1cb004ar129],[4,16470897020,3953916412,1933426448,2904879620,39356067098,400,10907195020,28091292286,4987872566,53559681624,8187200551,968756124,21911725918,6634418038,1090719502]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar130,lp38e1cb004ar137,lp38e1cb004ar131],[4,16470897020,3953916412,1933426448,11658435691,3124006048,35245346184,400,33079164852,61561997024,8187200551,968756124,26899598484,12003473100,145243981,945475521]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar16,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar120,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar137,lp38e1cb004ar136,lp38e1cb004ar139],[220,905899336100,217465402660,106338454640,182514851960,2587990541300,22000,1529540009940,193209371280,3203394984360,450296030305,53281586820,1189663859700,26774630117,386680391245,33214942493]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar126,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar136,lp38e1cb004ar140],[12,49412691060,11861749236,5800279344,8714638860,118068201294,1200,21814390040,84273876858,14963617698,160679044872,24561601653,2906268372,65735177754,8996059094,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar42,lp38e1cb004ar126,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar136,lp38e1cb004ar141],[24,98825382120,23723498472,11600558688,27403089368,17429277720,266063637984,2400,21814390040,198474989112,364986869824,49123203306,5812536744,161397590904,4290573504,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar134,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar142,lp38e1cb004ar135],[4,16470897020,3953916412,1933426448,27539606832,8002315400,400,10549615228,22529549624,48377639396,48810822308,8187200551,968756124,4370048860,10907195020,1090719502]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar142,lp38e1cb004ar138],[4,16470897020,3953916412,1933426448,8002315400,10363956456,32721649060,400,21456874248,11622290604,53559681624,8187200551,968756124,15277307880,10907195020,1090719502]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar114,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar130,lp38e1cb004ar137,lp38e1cb004ar139],[180,741190365900,177926238540,87004190160,140580272160,1819209292100,233168713820,18000,1488562418340,2770289866080,368424024795,43594025580,1210481931780,73818861860,18194414836,30887962754]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar142,lp38e1cb004ar140],[12,49412691060,11861749236,5800279344,13099751180,9277479328,109072142200,1200,75277817764,23959676792,160679044872,24561601653,2906268372,56739118660,21814390040,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar77,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar142,lp38e1cb004ar141],[24,98825382120,23723498472,11600558688,94538816,9973811648,261678525664,2400,196282432952,4385112320,364986869824,49123203306,5812536744,159205034744,21814390040,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar143,lp38e1cb004ar87,lp38e1cb004ar88,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar130,lp38e1cb004ar144],[4,16470897020,3953916412,1933426448,11838644908,2904943620,400,25078203514,33079164852,2904879620,64466876644,8187200551,968756124,26899598484,16360792530,1090719502]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar135,lp38e1cb004ar125],[4,16470897020,3953916412,1933426448,53820879516,8002315400,52562545368,44343939664,400,33079164852,97188461704,8187200551,968756124,26899598484,1090719502,10907195020]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar88,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar127],[4,16470897020,3953916412,1933426448,56725759136,55467424988,22529549624,400,10907195020,33079164852,2904879620,97188461704,8187200551,968756124,26899598484,1090719502]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar42,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar88,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar134,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar129],[4,16470897020,3953916412,1933426448,7459076836,400,10907195020,6179566368,22529549624,2904879620,44343939664,17933152944,35626528680,8187200551,968756124,1090719502]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar145,lp38e1cb004ar131],[44,181179867220,43493080532,21267690928,52123521186,767909240,32828248048,487783336304,4400,363870813372,676414058024,90059206061,10656317364,295895583324,3272158506,8725756016]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar42,lp38e1cb004ar126,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar132],[12,49412691060,11861749236,5800279344,17992118188,8714638860,109072142200,1200,21814390040,75277817764,23959676792,160679044872,24561601653,2906268372,56739118660,545359751]⟩]
private theorem lp38e1cb004ak9:FQ.allOk 16 lp38e1cb004ac9=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac10:List FQ.C:=[⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar42,lp38e1cb004ar126,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar133],[24,98825382120,23723498472,11600558688,35984236376,17429277720,261773064480,2400,21814390040,194184415608,4290573504,364986869824,49123203306,5812536744,157107017400,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar138,lp38e1cb004ar125],[4,16470897020,3953916412,1933426448,8002315400,10363956456,54536039100,400,21456874248,11622290604,53559681624,8187200551,968756124,15277307880,1090719502,10907195020]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar88,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar134,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar127],[4,16470897020,3953916412,1933426448,28992046642,400,10907195020,10549615228,2904879620,22529549624,46925199586,50263262118,8187200551,968756124,4370048860,1090719502]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar88,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar129],[4,16470897020,3953916412,1933426448,7459076836,35626528680,400,10907195020,24361753868,2904879620,8717410984,53559681624,8187200551,968756124,18182187500,1090719502]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar88,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar132],[12,49412691060,11861749236,5800279344,562840468,117786781060,1200,21814390040,83992456624,8714638860,15245037932,160679044872,24561601653,2906268372,65453757520,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar88,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar133],[24,98825382120,23723498472,11600558688,13138704216,27403089368,266063637984,2400,21814390040,198474989112,17429277720,364986869824,49123203306,5812536744,161397590904,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar145,lp38e1cb004ar139],[44,181179867220,43493080532,21267690928,52123521186,767909240,32828248048,487783336304,4400,363870813372,676414058024,90059206061,10656317364,295895583324,3272158506,8725756016]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar42,lp38e1cb004ar126,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar140],[12,49412691060,11861749236,5800279344,17992118188,8714638860,109072142200,1200,21814390040,75277817764,23959676792,160679044872,24561601653,2906268372,56739118660,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar42,lp38e1cb004ar126,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar88,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar141],[24,98825382120,23723498472,11600558688,27403089368,13138704216,266063637984,2400,21814390040,198474989112,4290573504,364986869824,49123203306,5812536744,161397590904,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar73,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar88,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar134,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar146,lp38e1cb004ar131],[20,82354485100,19769582060,9667132240,16800691725,2000,30897831840,112647748120,14524398100,221719698320,71018072630,251316310590,40936002755,4843780620,1636079253,3817518257]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar42,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar88,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar134,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar132],[12,49412691060,11861749236,5800279344,562840468,1200,21814390040,18538699104,67588648872,8714638860,133031818992,42892263812,117786781060,24561601653,2906268372,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar42,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar88,lp38e1cb004ar78,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar133],[24,98825382120,23723498472,11600558688,279202342200,559530365336,2400,21814390040,37077398208,135177297744,17429277720,266063637984,364986869824,49123203306,5812536744,545359751]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar122,lp38e1cb004ar87,lp38e1cb004ar88,lp38e1cb004ar79,lp38e1cb004ar134,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar127],[4,16470897020,3953916412,1933426448,28992046642,22529549624,400,10907195020,33079164852,2904879620,69454749210,27733712494,8187200551,968756124,26899598484,1090719502]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar42,lp38e1cb004ar126,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar146,lp38e1cb004ar131],[20,82354485100,19769582060,9667132240,31872905895,59193224540,14524398100,221719698320,2000,165395824260,322334383220,40936002755,4843780620,134497992420,1636079253,3817518257]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar112,lp38e1cb004ar42,lp38e1cb004ar126,lp38e1cb004ar113,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar79,lp38e1cb004ar117,lp38e1cb004ar118,lp38e1cb004ar92,lp38e1cb004ar146,lp38e1cb004ar139],[20,82354485100,19769582060,9667132240,31872905895,59193224540,14524398100,221719698320,2000,165395824260,322334383220,40936002755,4843780620,134497992420,1636079253,3817518257]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar86,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar73,lp38e1cb004ar115,lp38e1cb004ar87,lp38e1cb004ar88,lp38e1cb004ar97,lp38e1cb004ar90,lp38e1cb004ar91,lp38e1cb004ar92,lp38e1cb004ar147,lp38e1cb004ar130],[6,24706345530,5930874618,2900139672,119592906960,27870560314,27870560314,600,3272158506,49618747278,23990270466,41872100431,1453134186,44527470278,40349397726,237855317210,120563737858]⟩]
private theorem lp38e1cb004ak10:FQ.allOk 16 lp38e1cb004ac10=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac11:List FQ.C:=[⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar97,lp38e1cb004ar90,lp38e1cb004ar91,lp38e1cb004ar92,lp38e1cb004ar147,lp38e1cb004ar130,lp38e1cb004ar137],[6,24706345530,5930874618,2900139672,138674939667,28364265630,21326243302,21326243302,600,49618747278,41872100431,1453134186,94695008792,40349397726,290209853306,120563737858,1636079253]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar97,lp38e1cb004ar90,lp38e1cb004ar91,lp38e1cb004ar92,lp38e1cb004ar147,lp38e1cb004ar130,lp38e1cb004ar145],[4,16470897020,3953916412,1933426448,92449959778,8002315400,17853227208,17853227208,400,33079164852,34277264049,968756124,48587079168,26899598484,211651893904,62197166872,1090719502]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar86,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar73,lp38e1cb004ar87,lp38e1cb004ar88,lp38e1cb004ar97,lp38e1cb004ar90,lp38e1cb004ar91,lp38e1cb004ar92,lp38e1cb004ar147,lp38e1cb004ar130,lp38e1cb004ar146],[6,24706345530,5930874618,2900139672,134317620237,32233438322,32233438322,600,49618747278,4357319430,52779295451,1453134186,46708909282,40349397726,312024243346,98749347818,1636079253]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar73,lp38e1cb004ar101,lp38e1cb004ar97,lp38e1cb004ar90,lp38e1cb004ar91,lp38e1cb004ar119,lp38e1cb004ar102,lp38e1cb004ar148,lp38e1cb004ar95,lp38e1cb004ar149],[4,16470897020,3953916412,1933426448,64466812644,49449656476,400,162631631824,2188389905,968756124,119999988000,2181439004,118287692160,10907195020,22529549624,2546189648]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar73,lp38e1cb004ar105,lp38e1cb004ar89,lp38e1cb004ar90,lp38e1cb004ar91,lp38e1cb004ar119,lp38e1cb004ar148,lp38e1cb004ar150,lp38e1cb004ar151,lp38e1cb004ar93],[4,16470897020,3953916412,1933426448,86996362268,26920106852,400,49436318960,185161181448,968756124,119999988000,2181439004,10907195020,162631631824,2546189648,7820777311]⟩,⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar16,lp38e1cb004ar73,lp38e1cb004ar105,lp38e1cb004ar89,lp38e1cb004ar90,lp38e1cb004ar91,lp38e1cb004ar119,lp38e1cb004ar148,lp38e1cb004ar95,lp38e1cb004ar150,lp38e1cb004ar151,lp38e1cb004ar96],[1,4117724255,988479103,483356612,28479117280,100,12359079740,24541204795,242189031,29999997000,545359751,2726798755,21749090567,40657907956,636547412,3482078314]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar153,lp38e1cb004ar154,lp38e1cb004ar86,lp38e1cb004ar126,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar155,lp38e1cb004ar156,lp38e1cb004ar157,lp38e1cb004ar97,lp38e1cb004ar158,lp38e1cb004ar159],[12,11861749236,5800279344,28405880460,3339507124,31745291584,31745291584,1200,6544317012,18538699104,31204301428,229679290540,49412691060,357817438280,81017402107,2906268372,230220280696]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar153,lp38e1cb004ar154,lp38e1cb004ar86,lp38e1cb004ar126,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar105,lp38e1cb004ar156,lp38e1cb004ar157,lp38e1cb004ar97,lp38e1cb004ar158,lp38e1cb004ar160,lp38e1cb004ar91,lp38e1cb004ar159],[12,11861749236,5800279344,28405880460,3339507124,31745291584,31745291584,1200,6544317012,198474989112,49412691060,357817438280,81017402107,2906268372,18538699104,229679290540,230220280696]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar153,lp38e1cb004ar154,lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar87,lp38e1cb004ar155,lp38e1cb004ar156,lp38e1cb004ar157,lp38e1cb004ar161,lp38e1cb004ar162,lp38e1cb004ar163,lp38e1cb004ar164,lp38e1cb004ar165],[12,11861749236,5800279344,298501980332,31745291584,31745291584,1200,6544317012,18538699104,161397590904,49412691060,27570070364,71621206760,130193193476,100027087220,2123786149,2906268372]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar116,lp38e1cb004ar77,lp38e1cb004ar166,lp38e1cb004ar167,lp38e1cb004ar168,lp38e1cb004ar169,lp38e1cb004ar170,lp38e1cb004ar171],[3,12353172765,28292472927,7936322896,7936322896,300,1636079253,4634674776,135223539,21326250351,7101470115,-2123786149,29127349708,38008953543,2965437309,1450069836,726567093]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar153,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar168,lp38e1cb004ar172,lp38e1cb004ar83,lp38e1cb004ar173,lp38e1cb004ar174,lp38e1cb004ar99,lp38e1cb004ar91,lp38e1cb004ar160],[12,49412691060,11861749236,201814400236,226880773572,31745291584,31745291584,1200,6544317012,152035814172,-2123786149,5800279344,2906268372,230220280696,198474989112,233018797664,18538699104]⟩]
private theorem lp38e1cb004ak11:FQ.allOk 16 lp38e1cb004ac11=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac12:List FQ.C:=[⟨[lp38e1cb004ar70,lp38e1cb004ar71,lp38e1cb004ar84,lp38e1cb004ar85,lp38e1cb004ar42,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar73,lp38e1cb004ar74,lp38e1cb004ar87,lp38e1cb004ar175,lp38e1cb004ar90,lp38e1cb004ar92,lp38e1cb004ar95,lp38e1cb004ar96,lp38e1cb004ar123,lp38e1cb004ar176,lp38e1cb004ar98],[12,49412691060,11861749236,5800279344,69488900432,107372216108,107372216108,1200,6544317012,99237494556,214744240216,2906268372,80698795452,293710671864,49965336033,214744240216,214744240216,441625013788]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar153,lp38e1cb004ar154,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar155,lp38e1cb004ar177,lp38e1cb004ar156,lp38e1cb004ar157,lp38e1cb004ar158,lp38e1cb004ar178,lp38e1cb004ar179],[5,4942395515,2416783060,11835783525,21337030859,24591450907,24591450907,500,2726798755,7724457960,37121745724,17541443131,34092738241,20588621275,103633614962,1210945155,39103886555,34092738241]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar153,lp38e1cb004ar154,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar180,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar87,lp38e1cb004ar177,lp38e1cb004ar156,lp38e1cb004ar157,lp38e1cb004ar97,lp38e1cb004ar158,lp38e1cb004ar92,lp38e1cb004ar179],[20,19769582060,9667132240,47343134100,147914341924,148815992184,129648912872,129648912872,2000,10907195020,43289391492,81404288512,82354485100,289402022872,39103886555,4843780620,12391559652,230220280696]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar153,lp38e1cb004ar154,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar180,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar177,lp38e1cb004ar156,lp38e1cb004ar157,lp38e1cb004ar158,lp38e1cb004ar160,lp38e1cb004ar91,lp38e1cb004ar178,lp38e1cb004ar179],[5,4942395515,2416783060,11835783525,21337030859,6526767531,24591450907,24591450907,500,2726798755,27565970710,20588621275,103633614962,1210945155,7724457960,24068210662,39103886555,34092738241]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar153,lp38e1cb004ar154,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar180,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar177,lp38e1cb004ar156,lp38e1cb004ar157,lp38e1cb004ar97,lp38e1cb004ar158,lp38e1cb004ar160,lp38e1cb004ar179],[20,19769582060,9667132240,47343134100,147914341924,28859594328,119956397856,129648912872,129648912872,2000,10907195020,110263882840,82354485100,289402022872,39103886555,4843780620,30897831840,230220280696]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar126,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar155,lp38e1cb004ar157,lp38e1cb004ar166,lp38e1cb004ar82,lp38e1cb004ar181,lp38e1cb004ar182,lp38e1cb004ar183,lp38e1cb004ar184],[3,12353172765,7101470115,7801075357,8635952138,7936322896,7936322896,300,1636079253,4634674776,49618747278,77101186805,-2123786149,2965437309,1450069836,28777535087,726567093,28777535087]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar126,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar155,lp38e1cb004ar157,lp38e1cb004ar166,lp38e1cb004ar185,lp38e1cb004ar186,lp38e1cb004ar83,lp38e1cb004ar187,lp38e1cb004ar184],[3,12353172765,7101470115,7801075357,8635952138,7936322896,7936322896,300,1636079253,4634674776,49618747278,77101186805,-2123786149,28777535087,2965437309,1450069836,726567093,28777535087]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar126,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar155,lp38e1cb004ar157,lp38e1cb004ar166,lp38e1cb004ar188,lp38e1cb004ar186,lp38e1cb004ar189,lp38e1cb004ar190,lp38e1cb004ar184],[3,12353172765,7101470115,7801075357,8635952138,7936322896,7936322896,300,1636079253,4634674776,49618747278,77101186805,-2123786149,28777535087,2965437309,1450069836,726567093,28777535087]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar126,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar155,lp38e1cb004ar156,lp38e1cb004ar166,lp38e1cb004ar191,lp38e1cb004ar192,lp38e1cb004ar193,lp38e1cb004ar194,lp38e1cb004ar184,lp38e1cb004ar195],[3,7101470115,7801075357,8635952138,7936322896,7936322896,300,1636079253,4634674776,49618747278,12353172765,-2123786149,2965437309,1450069836,6537589662,726567093,28777535087,20729192477]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar116,lp38e1cb004ar77,lp38e1cb004ar166,lp38e1cb004ar167,lp38e1cb004ar192,lp38e1cb004ar193,lp38e1cb004ar194,lp38e1cb004ar196,lp38e1cb004ar197,lp38e1cb004ar198],[3,28292472927,7936322896,7936322896,300,1636079253,4634674776,135223539,21326250351,7101470115,-2123786149,29127349708,1450069836,6537589662,726567093,2965437309,5082905301,-12353172765]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar116,lp38e1cb004ar77,lp38e1cb004ar166,lp38e1cb004ar167,lp38e1cb004ar192,lp38e1cb004ar194,lp38e1cb004ar196,lp38e1cb004ar197,lp38e1cb004ar199,lp38e1cb004ar200],[3,28292472927,7936322896,7936322896,300,1636079253,4634674776,135223539,21326250351,7101470115,-2123786149,29127349708,1450069836,726567093,2965437309,5082905301,-2419865407,4117724255]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar116,lp38e1cb004ar77,lp38e1cb004ar156,lp38e1cb004ar166,lp38e1cb004ar167,lp38e1cb004ar192,lp38e1cb004ar194,lp38e1cb004ar184,lp38e1cb004ar196,lp38e1cb004ar197,lp38e1cb004ar201],[12,113169891708,31745291584,31745291584,1200,6544317012,18538699104,85034554326,28405880460,23262332412,-8495144596,116509398832,5800279344,2906268372,135223539,11861749236,20196397665,26150358648]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar154,lp38e1cb004ar42,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar87,lp38e1cb004ar177,lp38e1cb004ar157,lp38e1cb004ar161,lp38e1cb004ar202,lp38e1cb004ar203,lp38e1cb004ar204,lp38e1cb004ar205,lp38e1cb004ar82,lp38e1cb004ar206],[12,49412691060,5800279344,151397801892,192293681520,3513497056,1200,6544317012,18538699104,53799196968,144342764228,65984211772,94390092232,50285603912,-148189289200,30955362703,11861749236,2906268372]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar153,lp38e1cb004ar154,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar26,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar87,lp38e1cb004ar177,lp38e1cb004ar157,lp38e1cb004ar202,lp38e1cb004ar204,lp38e1cb004ar207,lp38e1cb004ar208],[20,82354485100,19769582060,9667132240,82305778772,18265429052,19167079312,259297825744,2000,10907195020,16359059316,14538772524,100571367824,207047537772,129648912872,-230220280696,34830403201,4843780620]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar26,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar87,lp38e1cb004ar177,lp38e1cb004ar157,lp38e1cb004ar202,lp38e1cb004ar204,lp38e1cb004ar209,lp38e1cb004ar82,lp38e1cb004ar181,lp38e1cb004ar187],[20,82354485100,82305778772,18265429052,19167079312,259297825744,2000,10907195020,16359059316,14538772524,100571367824,207047537772,129648912872,-230220280696,34830403201,19769582060,9667132240,4843780620]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar153,lp38e1cb004ar86,lp38e1cb004ar126,lp38e1cb004ar180,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar87,lp38e1cb004ar177,lp38e1cb004ar157,lp38e1cb004ar204,lp38e1cb004ar172,lp38e1cb004ar83,lp38e1cb004ar173,lp38e1cb004ar210,lp38e1cb004ar211],[2,8235448510,1976958206,4734313410,51033461172,7573049598,200,1090719502,3089783184,8966532828,7739862490,-16539582426,5103651731,966713224,484378062,32412228218,104719569226]⟩]
private theorem lp38e1cb004ak12:FQ.allOk 17 lp38e1cb004ac12=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac13:List FQ.C:=[⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar153,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar204,lp38e1cb004ar168,lp38e1cb004ar172,lp38e1cb004ar83,lp38e1cb004ar173,lp38e1cb004ar174,lp38e1cb004ar99,lp38e1cb004ar91,lp38e1cb004ar212],[4,16470897020,3953916412,120180286052,107372216108,400,2181439004,6179566368,31745291584,114169187892,-5998810647,1933426448,968756124,129648912872,66158329704,119999988000,31745291584]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar153,lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar157,lp38e1cb004ar204,lp38e1cb004ar172,lp38e1cb004ar83,lp38e1cb004ar173,lp38e1cb004ar174,lp38e1cb004ar99,lp38e1cb004ar91,lp38e1cb004ar213],[20,82354485100,19769582060,176320222384,120180286052,120180286052,2000,10907195020,30897831840,150235776852,-201814400236,30096089791,9667132240,4843780620,47343134100,330791648520,119278795792,201814400236]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar153,lp38e1cb004ar86,lp38e1cb004ar42,lp38e1cb004ar126,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar75,lp38e1cb004ar214,lp38e1cb004ar157,lp38e1cb004ar204,lp38e1cb004ar172,lp38e1cb004ar83,lp38e1cb004ar173,lp38e1cb004ar99,lp38e1cb004ar215],[4,16470897020,3953916412,489542139248,372194146008,15993513644,179332024020,179332024020,400,6179566368,2181439004,427213468700,-238946036712,79304323355,1933426448,968756124,66158329704,241127475716]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar153,lp38e1cb004ar16,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar161,lp38e1cb004ar204,lp38e1cb004ar168,lp38e1cb004ar172,lp38e1cb004ar83,lp38e1cb004ar173,lp38e1cb004ar174,lp38e1cb004ar99,lp38e1cb004ar107,lp38e1cb004ar216],[4,16470897020,3953916412,227552502160,400,2181439004,6179566368,120180286052,31745291584,114169187892,-5998810647,1933426448,968756124,129648912872,66158329704,-180298052,31745291584]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar153,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar105,lp38e1cb004ar155,lp38e1cb004ar157,lp38e1cb004ar204,lp38e1cb004ar172,lp38e1cb004ar83,lp38e1cb004ar173,lp38e1cb004ar160,lp38e1cb004ar217],[20,82354485100,19769582060,47343134100,147914341924,129648912872,129648912872,2000,10907195020,249387360008,81404288512,207047537772,-230220280696,34830403201,9667132240,4843780620,30897831840,230220280696]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar154,lp38e1cb004ar16,lp38e1cb004ar81,lp38e1cb004ar214,lp38e1cb004ar155,lp38e1cb004ar177,lp38e1cb004ar161,lp38e1cb004ar218,lp38e1cb004ar204,lp38e1cb004ar219,lp38e1cb004ar168,lp38e1cb004ar220,lp38e1cb004ar82,lp38e1cb004ar221,lp38e1cb004ar222],[36,148238073180,17400838032,555570730800,3600,5728926708,63451812,152107090748,364978592864,374947185896,1047983515288,140712689144,1052285729508,-204487392519,35585247708,8718805116,13904024328]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar154,lp38e1cb004ar81,lp38e1cb004ar87,lp38e1cb004ar204,lp38e1cb004ar168,lp38e1cb004ar220,lp38e1cb004ar82,lp38e1cb004ar221,lp38e1cb004ar92,lp38e1cb004ar223,lp38e1cb004ar224,lp38e1cb004ar91,lp38e1cb004ar225,lp38e1cb004ar226,lp38e1cb004ar227],[2,8235448510,966713224,200,16539582426,26843054027,79025410416,-12452770889,1976958206,484378062,13449799242,26843054027,108874013523,33156939973,48951794644,1090719502,37813462262]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar154,lp38e1cb004ar86,lp38e1cb004ar180,lp38e1cb004ar81,lp38e1cb004ar87,lp38e1cb004ar168,lp38e1cb004ar220,lp38e1cb004ar82,lp38e1cb004ar221,lp38e1cb004ar92,lp38e1cb004ar228,lp38e1cb004ar91,lp38e1cb004ar229,lp38e1cb004ar225,lp38e1cb004ar230],[84,345888837420,40601955408,956960561596,536861080540,8400,694662461892,1064250699204,40687757229,83032244652,20343878604,564891568164,53686108054,2519999748000,61561997024,758119398376,2814095445424]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar154,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar81,lp38e1cb004ar87,lp38e1cb004ar204,lp38e1cb004ar168,lp38e1cb004ar220,lp38e1cb004ar82,lp38e1cb004ar221,lp38e1cb004ar92,lp38e1cb004ar231,lp38e1cb004ar228,lp38e1cb004ar91,lp38e1cb004ar232],[4,16470897020,1933426448,34875312844,61561997024,400,33079164852,43140633342,136959871408,-16906005667,3953916412,968756124,26899598484,32233438322,1090719502,119999988000,76577377986]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar154,lp38e1cb004ar81,lp38e1cb004ar87,lp38e1cb004ar204,lp38e1cb004ar168,lp38e1cb004ar220,lp38e1cb004ar82,lp38e1cb004ar221,lp38e1cb004ar92,lp38e1cb004ar223,lp38e1cb004ar228,lp38e1cb004ar224,lp38e1cb004ar91,lp38e1cb004ar233,lp38e1cb004ar225],[72,296476146360,34801676064,7200,595424967336,758375902531,2428966690094,-297045902956,71170495416,17437610232,484192772712,569308591221,18906731131,2350205802955,1590691192779,1452439810,968181899682]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar154,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar81,lp38e1cb004ar87,lp38e1cb004ar204,lp38e1cb004ar168,lp38e1cb004ar220,lp38e1cb004ar82,lp38e1cb004ar221,lp38e1cb004ar92,lp38e1cb004ar231,lp38e1cb004ar91,lp38e1cb004ar233,lp38e1cb004ar232],[4,16470897020,1933426448,56689702884,107372216108,400,33079164852,15872645792,82423896308,-5998810647,3953916412,968756124,26899598484,15872645792,119999988000,2181439004,82030975496]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar154,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar81,lp38e1cb004ar75,lp38e1cb004ar204,lp38e1cb004ar219,lp38e1cb004ar168,lp38e1cb004ar220,lp38e1cb004ar82,lp38e1cb004ar221,lp38e1cb004ar228,lp38e1cb004ar107,lp38e1cb004ar216,lp38e1cb004ar99],[4,16470897020,1933426448,9468626820,3802766040,400,6179566368,17614840680,57759230984,85908286084,-16906005667,3953916412,968756124,1090719502,-111036935936,6707645660,66158329704]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar154,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar180,lp38e1cb004ar81,lp38e1cb004ar87,lp38e1cb004ar204,lp38e1cb004ar168,lp38e1cb004ar220,lp38e1cb004ar82,lp38e1cb004ar221,lp38e1cb004ar92,lp38e1cb004ar234,lp38e1cb004ar91,lp38e1cb004ar230],[4,16470897020,1933426448,53097406900,105190777104,11264774812,400,33079164852,-22171969832,6334665060,12934102217,3953916412,968756124,26899598484,1090719502,141814378040,119360431536]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar154,lp38e1cb004ar112,lp38e1cb004ar42,lp38e1cb004ar81,lp38e1cb004ar87,lp38e1cb004ar161,lp38e1cb004ar218,lp38e1cb004ar204,lp38e1cb004ar168,lp38e1cb004ar220,lp38e1cb004ar82,lp38e1cb004ar221,lp38e1cb004ar92,lp38e1cb004ar235,lp38e1cb004ar236],[12,49412691060,5800279344,70259977820,176550993324,1200,99237494556,536550957324,240412316132,620926714464,432239978572,-83439602061,11861749236,2906268372,80698795452,133031818992,6544317012]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar153,lp38e1cb004ar154,lp38e1cb004ar126,lp38e1cb004ar180,lp38e1cb004ar81,lp38e1cb004ar75,lp38e1cb004ar214,lp38e1cb004ar177,lp38e1cb004ar161,lp38e1cb004ar218,lp38e1cb004ar204,lp38e1cb004ar219,lp38e1cb004ar168,lp38e1cb004ar237,lp38e1cb004ar238],[28,115296279140,27677414884,13533985136,177091682712,10858673020,2800,43256964576,15270073028,154369435976,100091021792,151101336504,303345973544,102111943880,357036834140,72531820585,6781292868]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar153,lp38e1cb004ar154,lp38e1cb004ar126,lp38e1cb004ar180,lp38e1cb004ar81,lp38e1cb004ar75,lp38e1cb004ar214,lp38e1cb004ar177,lp38e1cb004ar161,lp38e1cb004ar218,lp38e1cb004ar204,lp38e1cb004ar219,lp38e1cb004ar168,lp38e1cb004ar165,lp38e1cb004ar239],[28,115296279140,27677414884,13533985136,177091682712,10858673020,2800,43256964576,15270073028,154369435976,100091021792,151101336504,303345973544,102111943880,357036834140,6781292868,72531820585]⟩]
private theorem lp38e1cb004ak13:FQ.allOk 17 lp38e1cb004ac13=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac14:List FQ.C:=[⟨[lp38e1cb004ar152,lp38e1cb004ar153,lp38e1cb004ar154,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar87,lp38e1cb004ar177,lp38e1cb004ar202,lp38e1cb004ar204,lp38e1cb004ar219,lp38e1cb004ar240,lp38e1cb004ar198,lp38e1cb004ar241],[6,5930874618,2900139672,99222934,57936461974,58206957052,32298595105,3694268777,600,3272158506,9269349552,26899598484,14302163164,-41201761648,34830403201,-31091961740,-24706345530,1453134186]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar153,lp38e1cb004ar154,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar87,lp38e1cb004ar177,lp38e1cb004ar202,lp38e1cb004ar204,lp38e1cb004ar219,lp38e1cb004ar199,lp38e1cb004ar200,lp38e1cb004ar241],[6,5930874618,2900139672,99222934,57936461974,58206957052,32298595105,3694268777,600,3272158506,9269349552,26899598484,14302163164,-41201761648,34830403201,-22856513230,8235448510,1453134186]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar153,lp38e1cb004ar154,lp38e1cb004ar112,lp38e1cb004ar16,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar177,lp38e1cb004ar218,lp38e1cb004ar202,lp38e1cb004ar204,lp38e1cb004ar219,lp38e1cb004ar242,lp38e1cb004ar201,lp38e1cb004ar241],[12,11861749236,5800279344,20032574842,96038794974,68334688329,3651039435,1200,6544317012,18538699104,66158329704,16096630855,32341824447,-50210261586,37467544692,12771232420,49412691060,2906268372]⟩]
private theorem lp38e1cb004ak14:FQ.allOk 17 lp38e1cb004ac14=true:=by decide +kernel
@[reducible] private noncomputable def lp38e1cb004ac15:List FQ.C:=[⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar180,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar177,lp38e1cb004ar157,lp38e1cb004ar166,lp38e1cb004ar82,lp38e1cb004ar181,lp38e1cb004ar243,lp38e1cb004ar183,lp38e1cb004ar244],[10,41177242550,23671567050,73957170962,14429797164,59978198928,64824456436,64824456436,1000,5453597510,15448915920,55131941420,103523768886,69660806402,9884791030,4833566120,28777535087,2421890310,28777535087]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar180,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar177,lp38e1cb004ar157,lp38e1cb004ar166,lp38e1cb004ar245,lp38e1cb004ar186,lp38e1cb004ar83,lp38e1cb004ar187,lp38e1cb004ar244],[10,41177242550,23671567050,73957170962,14429797164,59978198928,64824456436,64824456436,1000,5453597510,15448915920,55131941420,103523768886,69660806402,28777535087,9884791030,4833566120,2421890310,28777535087]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar71,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar42,lp38e1cb004ar180,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar177,lp38e1cb004ar157,lp38e1cb004ar166,lp38e1cb004ar246,lp38e1cb004ar186,lp38e1cb004ar189,lp38e1cb004ar190,lp38e1cb004ar244],[10,41177242550,23671567050,73957170962,14429797164,59978198928,64824456436,64824456436,1000,5453597510,15448915920,55131941420,103523768886,69660806402,28777535087,9884791030,4833566120,2421890310,28777535087]⟩,⟨[lp38e1cb004ar152,lp38e1cb004ar86,lp38e1cb004ar16,lp38e1cb004ar180,lp38e1cb004ar26,lp38e1cb004ar72,lp38e1cb004ar81,lp38e1cb004ar74,lp38e1cb004ar75,lp38e1cb004ar76,lp38e1cb004ar177,lp38e1cb004ar77,lp38e1cb004ar156,lp38e1cb004ar247,lp38e1cb004ar248,lp38e1cb004ar249,lp38e1cb004ar193,lp38e1cb004ar250,lp38e1cb004ar244],[6,6404034682,41254740358,33726329888,17996431941,17996431941,600,3272158506,9269349552,542643968,30660410992,7798905548,24706345530,19338460811,5930874618,2900139672,77461920204,1453134186,16096685220]⟩]
private theorem lp38e1cb004ak15:FQ.allOk 18 lp38e1cb004ac15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x330:Rules53 .f 256 ⟨26843054027,26843054027,-29999997000,5998810647,18477094675,-24475889322,-1937512249,0,4117724255,22108732617,545359751,1544891592,-12669651181,100,988479103,483356612,242189031⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp38e1cb004ak7 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp38e1cb004ak5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp38e1cb004ak0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.floor ur erz t0 y0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp38e1cb004ak0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.cz av ur erz t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp38e1cb004ak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp38e1cb004ak2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d2x0
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp38e1cb004ak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp38e1cb004ak2 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp38e1cb004ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp38e1cb004ak2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp38e1cb004ak0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp38e1cb004ak2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.cz ut erz hz.hw t0 y0 d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw t0 y0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d1x2 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp38e1cb004ak0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp38e1cb004ak2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw t0 y0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d1x2 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.cz ut av erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0 d3x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp38e1cb004ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp38e1cb004ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz ut ezr erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.q.ha h.cz ut erz t0 y0 d1x0 d1x2 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ue erz t0 y0 d1x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz re ut ez erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp38e1cb004ak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp38e1cb004ak2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp38e1cb004ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp38e1cb004ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp38e1cb004ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp38e1cb004ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz ut ezr erz t0 y0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp38e1cb004ak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp38e1cb004ak2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp38e1cb004ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp38e1cb004ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz t0 y0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp38e1cb004ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp38e1cb004ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz ut ezr erz t0 y0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d2x0
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp38e1cb004ak4 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp38e1cb004ak7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos ut ez kwz y0 d0x0 d1x0 d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 lp38e1cb004ak0 1 d1x0 d4x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp38e1cb004ak7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ay y0 d1x0 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp38e1cb004ak7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp38e1cb004ak7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez tf y0 d1x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.floor ut ez tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.floor ut ez tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz ut ez tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp38e1cb004ak0 0 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp38e1cb004ak4 0 h.q.hv.1 ez kwz tf d4x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lp38e1cb004ak1 0 d1x0 d3x0 d5x0)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp38e1cb004ak7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos ez kwz y0 d0x0 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp38e1cb004ak7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos y0 d0x0 d3x0 d4x0 d5x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp38e1cb004ak4 0 h.q.hv.1 ez kwz tf d4x0)
       ·rcases step53 T (15) with d5x0|d5x0
        ·rcases h.neg hz with d6x0|⟨d6x0,d6x1⟩
         ·rcases step53 T (10) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz uk tf y0 d0x0 d2x1 d3x0 d3x2 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp38e1cb004ak7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos uk y0 d0x0 d3x0 d4x0 d6x0 d7x0
         ·rcases splitGap53 h.modT (by decide) (3) with d7x0|d7x0
          ·rcases splitMultiple53 hb0 (by decide) (-2) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz um kwz y0 d0x0 d2x1 d3x2 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak11 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz um kwz y0 d0x0 d2x1 d3x2 d4x0 d6x0 d7x0 d8x0
          ·exact False.elim (FQ.f2 lp38e1cb004ak1 1 d3x0 d5x0 d7x0)
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lp38e1cb004ak1 2 um d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp38e1cb004ak7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos um uk kwz y0 d0x0 d4x0 d6x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp38e1cb004ak7 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos h.pay.pole.1 tf y0 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp38e1cb004ak7 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos h.pay.pole.1 kz tf y0 d0x0 d0x5 ve d1x1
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv av cm hg z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak11 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 z0x1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak11 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp38e1cb004ak0 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak11 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak11 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak11 8 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp38e1cb004ak15 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp38e1cb004ak15 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp38e1cb004ak15 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak11 9 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ue hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp38e1cb004ak15 3 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 8 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp38e1cb004ak0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 9 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ue hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 10 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ue hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 11 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ue cm hk rv xmu y d0x0 d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f8 lp38e1cb004ak5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp38e1cb004ak5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 12 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·rcases step53 k (165) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lp38e1cb004ak5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·rcases step53 i (0) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp38e1cb004ak6 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d0x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak12 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.cz h.pay.pos ut av hg high.eq wax0 wax1 wax2 d1x0 d2x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp38e1cb004ak11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 1 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 d1x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 3 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp38e1cb004ak0 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 5 ζ h.q.hc h.q.hX h.q.hi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
     ·exact False.elim (FQ.f6 lp38e1cb004ak4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0)
     ·rcases step53 r (170) with d2x0|d2x0
      ·exact False.elim (FQ.f5 lp38e1cb004ak3 0 h.q.ha hg high.eq d0x1 d1x0 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (825) with d4x0|d4x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
         ·rcases step53 p (798) with d6x0|d6x0
          ·exact False.elim (FQ.f9 lp38e1cb004ak6 1 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d5x0 d6x0)
          ·rcases step53 k (213) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 6 ζ h.q.hc h.q.hX h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d2x0 d3x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut g0x0 wax0 wax1 wax2 d0x0 d0x3 d3x0 d4x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 8 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d3x0 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 9 ζ h.q.hc h.q.hX h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 i (0) with d2x0|d2x0
      ·rcases step53 k (213) with d3x0|d3x0
       ·exact False.elim (FQ.f8 lp38e1cb004ak5 4 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0
      ·exact False.elim (FQ.f3 lp38e1cb004ak2 1 h.q.he.2 d0x1 d1x0 d2x0)
     ·exact False.elim (FQ.f6 lp38e1cb004ak4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 13 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 13 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.ha h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak13 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.ha h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak14 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak14 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp38e1cb004ak14 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x330

section ProofsLocalPay71PriceProofF12863x192
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpcdff8c6fedr0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpcdff8c6fedr1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpcdff8c6fedr2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lpcdff8c6fedr3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lpcdff8c6fedr4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpcdff8c6fedr5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lpcdff8c6fedr6:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpcdff8c6fedr7:FQ.R:=.le (.v 1) (.k 355)
private noncomputable def lpcdff8c6fedr8:FQ.R:=.le (.mul (4) (.add (.k 88) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpcdff8c6fedr9:FQ.R:=.le (.v 1) (.k 359)
private noncomputable def lpcdff8c6fedr10:FQ.R:=.le (.mul (4) (.add (.k 89) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpcdff8c6fedr11:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpcdff8c6fedr12:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpcdff8c6fedr13:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpcdff8c6fedr14:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpcdff8c6fedr15:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpcdff8c6fedr16:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpcdff8c6fedr17:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpcdff8c6fedr18:FQ.R:=.le (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.neg (.k 256))
private noncomputable def lpcdff8c6fedr19:FQ.R:=.le (.v 1) (.add (.v 2) (.v 4))
private noncomputable def lpcdff8c6fedr20:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 31))
private noncomputable def lpcdff8c6fedr21:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 256))
private noncomputable def lpcdff8c6fedr22:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def lpcdff8c6fedr23:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpcdff8c6fedr24:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lpcdff8c6fedr25:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 32))
private noncomputable def lpcdff8c6fedr26:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lpcdff8c6fedr27:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lpcdff8c6fedr28:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lpcdff8c6fedr29:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lpcdff8c6fedr30:FQ.R:=.le (.v 3) (.k 170)
private noncomputable def lpcdff8c6fedr31:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpcdff8c6fedr32:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpcdff8c6fedr33:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 256))
private noncomputable def lpcdff8c6fedr34:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 31))
private noncomputable def lpcdff8c6fedr35:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpcdff8c6fedr36:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpcdff8c6fedr37:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lpcdff8c6fedr38:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lpcdff8c6fedr39:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lpcdff8c6fedr40:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def lpcdff8c6fedr41:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpcdff8c6fedr42:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lpcdff8c6fedr43:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpcdff8c6fedr44:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lpcdff8c6fedr45:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpcdff8c6fedr46:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lpcdff8c6fedr47:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpcdff8c6fedr48:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 84))
private noncomputable def lpcdff8c6fedr49:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpcdff8c6fedr50:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpcdff8c6fedr51:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpcdff8c6fedr52:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpcdff8c6fedr53:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lpcdff8c6fedr54:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lpcdff8c6fedr55:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def lpcdff8c6fedr56:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lpcdff8c6fedr57:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpcdff8c6fedr58:FQ.R:=.le (.v 6) (.k 172)
private noncomputable def lpcdff8c6fedr59:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lpcdff8c6fedr60:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lpcdff8c6fedr61:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lpcdff8c6fedr62:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def lpcdff8c6fedr63:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def lpcdff8c6fedr64:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 5)
private noncomputable def lpcdff8c6fedr65:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpcdff8c6fedr66:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcdff8c6fedr67:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpcdff8c6fedr68:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpcdff8c6fedr69:FQ.R:=.le (.k 256) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpcdff8c6fedr70:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpcdff8c6fedr71:FQ.R:=.le (.v 3) (.add (.add (.mul (2) (.v 4)) (.v 2)) (.k 1))
private noncomputable def lpcdff8c6fedr72:FQ.R:=.le (.v 5) (.add (.v 4) (.v 2))
private noncomputable def lpcdff8c6fedr73:FQ.R:=.le (.k 256) (.mul (4) (.add (.sub (.v 6) (.v 4)) (.v 5)))
private noncomputable def lpcdff8c6fedr74:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 7)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 5))) (.v 3)) (.v 0)))) (.mul (15) (.sub (.k 1) (.v 0)))) (.mul (42) (.v 2))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 0))) (.v 1)) (.mul (2) (.v 2)))))
private noncomputable def lpcdff8c6fedr75:FQ.R:=.le (.v 7) (.k 351)
private noncomputable def lpcdff8c6fedr76:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpcdff8c6fedr77:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcdff8c6fedr78:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lpcdff8c6fedr79:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpcdff8c6fedr80:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpcdff8c6fedr81:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lpcdff8c6fedr82:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lpcdff8c6fedr83:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lpcdff8c6fedr84:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lpcdff8c6fedr85:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 256))
private noncomputable def lpcdff8c6fedr86:FQ.R:=.le (.v 7) (.k 212)
private noncomputable def lpcdff8c6fedr87:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lpcdff8c6fedr88:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lpcdff8c6fedr89:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpcdff8c6fedr90:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def lpcdff8c6fedr91:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def lpcdff8c6fedr92:FQ.R:=.le (.sub (.v 7) (.v 4)) (.mul (2) (.k 85))
private noncomputable def lpcdff8c6fedr93:FQ.R:=.le (.v 5) (.k 283)
private noncomputable def lpcdff8c6fedr94:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 0)
private noncomputable def lpcdff8c6fedr95:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 7)
private noncomputable def lpcdff8c6fedr96:FQ.R:=.le (.v 5) (.k 286)
private noncomputable def lpcdff8c6fedr97:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lpcdff8c6fedr98:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lpcdff8c6fedr99:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lpcdff8c6fedr100:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lpcdff8c6fedr101:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpcdff8c6fedr102:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lpcdff8c6fedr103:FQ.R:=.le (.v 8) (.k 213)
private noncomputable def lpcdff8c6fedr104:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lpcdff8c6fedr105:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def lpcdff8c6fedr106:FQ.R:=.eq (.v 3) (.k 256)
private noncomputable def lpcdff8c6fedr107:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 2))) (.mul (6) (.k 256))
private noncomputable def lpcdff8c6fedr108:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 2))) (.v 4)) (.v 0))) (.mul (4) (.v 7))) (.mul (10) (.v 1))) (.mul (48) (.v 8))) (.k 28)) (.v 9)
private noncomputable def lpcdff8c6fedr109:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpcdff8c6fedr110:FQ.R:=.le (.v 9) (.k 283)
private noncomputable def lpcdff8c6fedr111:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 6)
private noncomputable def lpcdff8c6fedr112:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def lpcdff8c6fedr113:FQ.R:=.le (.sub (.v 7) (.mul (2) (.v 1))) (.mul (4) (.k 89))
private noncomputable def lpcdff8c6fedr114:FQ.R:=.le (.v 7) (.k 352)
private noncomputable def lpcdff8c6fedr115:FQ.R:=.le (.v 9) (.k 286)
private noncomputable def lpcdff8c6fedr116:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lpcdff8c6fedr117:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def lpcdff8c6fedr118:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lpcdff8c6fedr119:FQ.R:=.eq (.v 5) (.k 256)
private noncomputable def lpcdff8c6fedr120:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpcdff8c6fedr121:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lpcdff8c6fedr122:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 85))
private noncomputable def lpcdff8c6fedr123:FQ.R:=.le (.v 10) (.k 283)
private noncomputable def lpcdff8c6fedr124:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lpcdff8c6fedr125:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 1))) (.mul (4) (.k 88))
private noncomputable def lpcdff8c6fedr126:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpcdff8c6fedr127:FQ.R:=.le (.v 10) (.k 304)
private noncomputable def lpcdff8c6fedr128:FQ.R:=.le (.v 9) (.k 340)
private noncomputable def lpcdff8c6fedr129:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-1020726699) (.v 3))) (.mul (22758278975) (.sub (.v 4) (.v 5)))) (.mul (-21737536276) (.v 6))) (.mul (-1020734699) (.sub (.v 7) (.v 5)))) (.mul (1658694955) (.v 8))) (.mul (1403150163) (.v 9))) (.mul (2050163564) (.v 10))) (.mul (100) (.v 11))) (.mul (962476723) (.v 12))) (.mul (1661789953) (.v 13))) (.mul (127591920) (.v 14))) (.k 0)
private noncomputable def lpcdff8c6fedr130:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpcdff8c6fedr131:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpcdff8c6fedr132:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpcdff8c6fedr133:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpcdff8c6fedr134:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpcdff8c6fedr135:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpcdff8c6fedr136:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpcdff8c6fedr137:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpcdff8c6fedr138:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpcdff8c6fedr139:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpcdff8c6fedr140:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpcdff8c6fedr141:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpcdff8c6fedr142:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpcdff8c6fedr143:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lpcdff8c6fedr144:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def lpcdff8c6fedr145:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpcdff8c6fedr146:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpcdff8c6fedr147:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpcdff8c6fedr148:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpcdff8c6fedr149:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lpcdff8c6fedr150:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpcdff8c6fedr151:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.neg (.k 2)))
private noncomputable def lpcdff8c6fedr152:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcdff8c6fedr153:FQ.R:=.le (.mul (256) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcdff8c6fedr154:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lpcdff8c6fedr155:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpcdff8c6fedr156:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpcdff8c6fedr157:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpcdff8c6fedr158:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpcdff8c6fedr159:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpcdff8c6fedr160:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpcdff8c6fedr161:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpcdff8c6fedr162:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lpcdff8c6fedr163:FQ.R:=.le (.mul (2) (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcdff8c6fedr164:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpcdff8c6fedr165:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpcdff8c6fedr166:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpcdff8c6fedr167:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpcdff8c6fedr168:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpcdff8c6fedr169:FQ.R:=.le (.k 256) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcdff8c6fedr170:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lpcdff8c6fedr171:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpcdff8c6fedr172:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpcdff8c6fedr173:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lpcdff8c6fedr174:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpcdff8c6fedr175:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpcdff8c6fedr176:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpcdff8c6fedr177:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lpcdff8c6fedr178:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpcdff8c6fedr179:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpcdff8c6fedr180:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpcdff8c6fedr181:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcdff8c6fedr182:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpcdff8c6fedr183:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lpcdff8c6fedr184:FQ.R:=.le (.add (.k 351) (.k 1)) (.v 9)
private noncomputable def lpcdff8c6fedr185:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpcdff8c6fedr186:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpcdff8c6fedr187:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpcdff8c6fedr188:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpcdff8c6fedr189:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpcdff8c6fedr190:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpcdff8c6fedr191:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpcdff8c6fedr192:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpcdff8c6fedr193:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpcdff8c6fedr194:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpcdff8c6fedr195:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpcdff8c6fedr196:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpcdff8c6fedr197:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpcdff8c6fedr198:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpcdff8c6fedr199:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpcdff8c6fedr200:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpcdff8c6fedr201:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpcdff8c6fedr202:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpcdff8c6fedr203:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpcdff8c6fedr204:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpcdff8c6fedr205:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lpcdff8c6fedr206:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def lpcdff8c6fedr207:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-1020726699) (.v 3))) (.mul (22758278975) (.sub (.v 4) (.v 5)))) (.mul (-21737536276) (.v 6))) (.mul (-1020734699) (.sub (.v 7) (.v 5)))) (.mul (1658694955) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (1403150163) (.v 9))) (.mul (2050163564) (.v 10))) (.mul (-12663028338) (.v 11))) (.mul (100) (.v 12))) (.mul (962476723) (.v 13))) (.mul (1661789953) (.v 14))) (.mul (127591920) (.v 15))) (.k 0)
private noncomputable def lpcdff8c6fedr208:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpcdff8c6fedr209:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpcdff8c6fedr210:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpcdff8c6fedr211:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpcdff8c6fedr212:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpcdff8c6fedr213:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lpcdff8c6fedr214:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lpcdff8c6fedr215:FQ.R:=.le (.mul (3) (.k 256)) (.v 14)
private noncomputable def lpcdff8c6fedr216:FQ.R:=.le (.mul (30) (.k 256)) (.v 15)
private noncomputable def lpcdff8c6fedr217:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lpcdff8c6fedr218:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lpcdff8c6fedr219:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def lpcdff8c6fedr220:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcdff8c6fedr221:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lpcdff8c6fedr222:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpcdff8c6fedr223:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpcdff8c6fedr224:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lpcdff8c6fedr225:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lpcdff8c6fedr226:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 15)
private noncomputable def lpcdff8c6fedr227:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpcdff8c6fedr228:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpcdff8c6fedr229:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lpcdff8c6fedr230:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpcdff8c6fedr231:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lpcdff8c6fedr232:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpcdff8c6fedr233:FQ.R:=.le (.mul (-15) (.k 256)) (.v 15)
private noncomputable def lpcdff8c6fedr234:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def lpcdff8c6fedr235:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lpcdff8c6fedr236:FQ.R:=.le (.mul (-10) (.k 256)) (.v 15)
private noncomputable def lpcdff8c6fedr237:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpcdff8c6fedr238:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lpcdff8c6fedr239:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lpcdff8c6fedr240:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def lpcdff8c6fedr241:FQ.R:=.le (.v 16) (.mul (3) (.k 256))
private noncomputable def lpcdff8c6fedr242:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def lpcdff8c6fedr243:FQ.R:=.le (.mul (6) (.k 256)) (.v 15)
private noncomputable def lpcdff8c6fedr244:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lpcdff8c6fedr245:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lpcdff8c6fedr246:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lpcdff8c6fedr247:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lpcdff8c6fedr248:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lpcdff8c6fedr249:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpcdff8c6fedr250:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lpcdff8c6fedr251:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpcdff8c6fedr252:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lpcdff8c6fedr253:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpcdff8c6fedr254:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lpcdff8c6fedr255:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lpcdff8c6fedr256:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpcdff8c6fedr257:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lpcdff8c6fedr258:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lpcdff8c6fedr259:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def lpcdff8c6fedr260:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lpcdff8c6fedr261:FQ.R:=.le (.mul (-13) (.k 256)) (.v 15)
private noncomputable def lpcdff8c6fedr262:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lpcdff8c6fedr263:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpcdff8c6fedr264:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 89))
private noncomputable def lpcdff8c6fedr265:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpcdff8c6fedr266:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lpcdff8c6fedr267:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpcdff8c6fedr268:FQ.R:=.le (.mul (-12) (.k 256)) (.v 15)
private noncomputable def lpcdff8c6fedr269:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpcdff8c6fedr270:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def lpcdff8c6fedr271:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 87))
private noncomputable def lpcdff8c6fedr272:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lpcdff8c6fedr273:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpcdff8c6fedr274:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lpcdff8c6fedr275:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def lpcdff8c6fedr276:FQ.R:=.le (.add (.k 359) (.k 1)) (.v 10)
private noncomputable def lpcdff8c6fedr277:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpcdff8c6fedr278:FQ.R:=.le (.add (.k 286) (.k 1)) (.v 9)
private noncomputable def lpcdff8c6fedr279:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpcdff8c6fedr280:FQ.R:=.le (.add (.k 352) (.k 1)) (.v 10)
private noncomputable def lpcdff8c6fedr281:FQ.R:=.le (.add (.k 283) (.k 1)) (.v 9)
private noncomputable def lpcdff8c6fedr282:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpcdff8c6fedr283:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcdff8c6fedr284:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def lpcdff8c6fedr285:FQ.R:=.le (.v 9) (.k 304)
private noncomputable def lpcdff8c6fedr286:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lpcdff8c6fedr287:FQ.R:=.le (.add (.k 304) (.k 1)) (.v 9)
private noncomputable def lpcdff8c6fedr288:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpcdff8c6fedr289:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def lpcdff8c6fedr290:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lpcdff8c6fedr291:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpcdff8c6fedr292:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpcdff8c6fedr293:FQ.R:=.le (.v 9) (.k 798)
private noncomputable def lpcdff8c6fedr294:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lpcdff8c6fedr295:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lpcdff8c6fedr296:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpcdff8c6fedr297:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpcdff8c6fedr298:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lpcdff8c6fedr299:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpcdff8c6fedr300:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lpcdff8c6fedr301:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpcdff8c6fedr302:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpcdff8c6fedr303:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpcdff8c6fedr304:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpcdff8c6fedr305:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcdff8c6fedr306:FQ.R:=.le (.mul (-9) (.k 256)) (.v 15)
private noncomputable def lpcdff8c6fedr307:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lpcdff8c6fedr308:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcdff8c6fedr309:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lpcdff8c6fedr310:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def lpcdff8c6fedr311:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 256))
private noncomputable def lpcdff8c6fedr312:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 256))
private noncomputable def lpcdff8c6fedr313:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcdff8c6fedr314:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 256))
private noncomputable def lpcdff8c6fedr315:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 256))
private noncomputable def lpcdff8c6fedr316:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcdff8c6fedr317:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def lpcdff8c6fedr318:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lpcdff8c6fedr319:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def lpcdff8c6fedr320:FQ.R:=.le (.v 17) (.mul (3) (.k 256))
private noncomputable def lpcdff8c6fedr321:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def lpcdff8c6fedr322:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lpcdff8c6fedr323:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lpcdff8c6fedc0:List FQ.C:=[⟨[lpcdff8c6fedr0,lpcdff8c6fedr1],[1,1]⟩,⟨[lpcdff8c6fedr1,lpcdff8c6fedr0],[1,1]⟩,⟨[lpcdff8c6fedr2,lpcdff8c6fedr3],[1,1]⟩]
private theorem lpcdff8c6fedk0:FQ.allOk 1 lpcdff8c6fedc0=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc1:List FQ.C:=[⟨[lpcdff8c6fedr0,lpcdff8c6fedr4,lpcdff8c6fedr5],[1,2,1]⟩,⟨[lpcdff8c6fedr6,lpcdff8c6fedr7,lpcdff8c6fedr8],[2,1,1]⟩,⟨[lpcdff8c6fedr6,lpcdff8c6fedr9,lpcdff8c6fedr10],[2,1,1]⟩,⟨[lpcdff8c6fedr6,lpcdff8c6fedr11,lpcdff8c6fedr4],[2,1,1]⟩]
private theorem lpcdff8c6fedk1:FQ.allOk 2 lpcdff8c6fedc1=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc2:List FQ.C:=[⟨[lpcdff8c6fedr12,lpcdff8c6fedr13],[1,1]⟩,⟨[lpcdff8c6fedr14,lpcdff8c6fedr15,lpcdff8c6fedr4,lpcdff8c6fedr16],[3,1,1,2]⟩]
private theorem lpcdff8c6fedk2:FQ.allOk 3 lpcdff8c6fedc2=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc3:List FQ.C:=[⟨[lpcdff8c6fedr14,lpcdff8c6fedr17,lpcdff8c6fedr18,lpcdff8c6fedr19,lpcdff8c6fedr20],[4,4,1,4,4]⟩,⟨[lpcdff8c6fedr21,lpcdff8c6fedr22,lpcdff8c6fedr23,lpcdff8c6fedr24,lpcdff8c6fedr25],[1,4,-4,4,4]⟩,⟨[lpcdff8c6fedr6,lpcdff8c6fedr26,lpcdff8c6fedr27,lpcdff8c6fedr28,lpcdff8c6fedr29,lpcdff8c6fedr30],[2,2,-1,1,1,4]⟩]
private theorem lpcdff8c6fedk3:FQ.allOk 5 lpcdff8c6fedc3=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc4:List FQ.C:=[⟨[lpcdff8c6fedr6,lpcdff8c6fedr31,lpcdff8c6fedr32,lpcdff8c6fedr33,lpcdff8c6fedr34],[4,4,4,1,4]⟩,⟨[lpcdff8c6fedr6,lpcdff8c6fedr35,lpcdff8c6fedr36,lpcdff8c6fedr37,lpcdff8c6fedr38,lpcdff8c6fedr39,lpcdff8c6fedr40],[3,2,3,4,1,1,6]⟩,⟨[lpcdff8c6fedr14,lpcdff8c6fedr17,lpcdff8c6fedr41,lpcdff8c6fedr37,lpcdff8c6fedr42,lpcdff8c6fedr43,lpcdff8c6fedr44],[5,3,3,4,1,6,3]⟩,⟨[lpcdff8c6fedr14,lpcdff8c6fedr17,lpcdff8c6fedr41,lpcdff8c6fedr45,lpcdff8c6fedr46,lpcdff8c6fedr47,lpcdff8c6fedr48],[5,3,3,3,4,1,6]⟩,⟨[lpcdff8c6fedr14,lpcdff8c6fedr17,lpcdff8c6fedr49,lpcdff8c6fedr50,lpcdff8c6fedr51,lpcdff8c6fedr52],[2,1,1,1,-3,1]⟩]
private theorem lpcdff8c6fedk4:FQ.allOk 6 lpcdff8c6fedc4=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc5:List FQ.C:=[⟨[lpcdff8c6fedr6,lpcdff8c6fedr53,lpcdff8c6fedr37,lpcdff8c6fedr54,lpcdff8c6fedr55,lpcdff8c6fedr56,lpcdff8c6fedr57,lpcdff8c6fedr58],[3,3,4,3,1,2,3,8]⟩,⟨[lpcdff8c6fedr6,lpcdff8c6fedr59,lpcdff8c6fedr60,lpcdff8c6fedr61,lpcdff8c6fedr62,lpcdff8c6fedr63,lpcdff8c6fedr64,lpcdff8c6fedr65],[20,20,4,16,-5,20,4,12]⟩]
private theorem lpcdff8c6fedk5:FQ.allOk 7 lpcdff8c6fedc5=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc6:List FQ.C:=[⟨[lpcdff8c6fedr6,lpcdff8c6fedr17,lpcdff8c6fedr41,lpcdff8c6fedr45,lpcdff8c6fedr66,lpcdff8c6fedr67,lpcdff8c6fedr68,lpcdff8c6fedr69,lpcdff8c6fedr70],[1,51,43,2,2,1,4,1,1]⟩,⟨[lpcdff8c6fedr6,lpcdff8c6fedr17,lpcdff8c6fedr41,lpcdff8c6fedr71,lpcdff8c6fedr72,lpcdff8c6fedr73,lpcdff8c6fedr74,lpcdff8c6fedr75,lpcdff8c6fedr76],[10,52,72,10,60,10,1,2,40]⟩,⟨[lpcdff8c6fedr6,lpcdff8c6fedr35,lpcdff8c6fedr36,lpcdff8c6fedr45,lpcdff8c6fedr77,lpcdff8c6fedr78,lpcdff8c6fedr79,lpcdff8c6fedr80,lpcdff8c6fedr81],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpcdff8c6fedr6,lpcdff8c6fedr35,lpcdff8c6fedr36,lpcdff8c6fedr45,lpcdff8c6fedr77,lpcdff8c6fedr78,lpcdff8c6fedr79,lpcdff8c6fedr80,lpcdff8c6fedr82],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpcdff8c6fedr6,lpcdff8c6fedr35,lpcdff8c6fedr59,lpcdff8c6fedr83,lpcdff8c6fedr84,lpcdff8c6fedr61,lpcdff8c6fedr85,lpcdff8c6fedr86],[12,8,4,4,12,8,-3,12]⟩,⟨[lpcdff8c6fedr87,lpcdff8c6fedr88,lpcdff8c6fedr89,lpcdff8c6fedr90,lpcdff8c6fedr91,lpcdff8c6fedr92,lpcdff8c6fedr93,lpcdff8c6fedr94,lpcdff8c6fedr65],[3,3,1,10,1,5,3,28,98]⟩,⟨[lpcdff8c6fedr87,lpcdff8c6fedr88,lpcdff8c6fedr89,lpcdff8c6fedr90,lpcdff8c6fedr91,lpcdff8c6fedr92,lpcdff8c6fedr95,lpcdff8c6fedr96,lpcdff8c6fedr65],[5,5,11,54,-10,27,28,5,210]⟩]
private theorem lpcdff8c6fedk6:FQ.allOk 8 lpcdff8c6fedc6=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc7:List FQ.C:=[⟨[lpcdff8c6fedr6,lpcdff8c6fedr97,lpcdff8c6fedr98,lpcdff8c6fedr99,lpcdff8c6fedr100,lpcdff8c6fedr90,lpcdff8c6fedr101,lpcdff8c6fedr102,lpcdff8c6fedr103,lpcdff8c6fedr104],[3,1,3,1,4,4,-1,2,4,1]⟩]
private theorem lpcdff8c6fedk7:FQ.allOk 9 lpcdff8c6fedc7=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc8:List FQ.C:=[⟨[lpcdff8c6fedr14,lpcdff8c6fedr17,lpcdff8c6fedr105,lpcdff8c6fedr106,lpcdff8c6fedr107,lpcdff8c6fedr108,lpcdff8c6fedr109,lpcdff8c6fedr110,lpcdff8c6fedr111,lpcdff8c6fedr112,lpcdff8c6fedr113],[20,8,20,40,15,4,40,4,220,192,16]⟩,⟨[lpcdff8c6fedr14,lpcdff8c6fedr17,lpcdff8c6fedr105,lpcdff8c6fedr106,lpcdff8c6fedr107,lpcdff8c6fedr108,lpcdff8c6fedr109,lpcdff8c6fedr114,lpcdff8c6fedr115,lpcdff8c6fedr112,lpcdff8c6fedr111],[20,40,20,40,15,4,40,16,4,192,220]⟩]
private theorem lpcdff8c6fedk8:FQ.allOk 10 lpcdff8c6fedc8=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc9:List FQ.C:=[⟨[lpcdff8c6fedr6,lpcdff8c6fedr17,lpcdff8c6fedr116,lpcdff8c6fedr117,lpcdff8c6fedr118,lpcdff8c6fedr119,lpcdff8c6fedr120,lpcdff8c6fedr121,lpcdff8c6fedr122,lpcdff8c6fedr123,lpcdff8c6fedr124,lpcdff8c6fedr125],[21,6,21,55,180,140,-30,3,49,3,19,12]⟩,⟨[lpcdff8c6fedr6,lpcdff8c6fedr17,lpcdff8c6fedr116,lpcdff8c6fedr117,lpcdff8c6fedr118,lpcdff8c6fedr126,lpcdff8c6fedr119,lpcdff8c6fedr120,lpcdff8c6fedr121,lpcdff8c6fedr127,lpcdff8c6fedr128,lpcdff8c6fedr103],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
private theorem lpcdff8c6fedk9:FQ.allOk 11 lpcdff8c6fedc9=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc10:List FQ.C:=[⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr132,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr135,lpcdff8c6fedr136,lpcdff8c6fedr137,lpcdff8c6fedr138,lpcdff8c6fedr139,lpcdff8c6fedr140,lpcdff8c6fedr141,lpcdff8c6fedr142],[1,1658694955,16000,23262441224,100,1403150163,2050163564,14999990500,6737553776,14999990500,8000,1020726699,962476723,1661789953,127591920]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr145,lpcdff8c6fedr6,lpcdff8c6fedr17,lpcdff8c6fedr146,lpcdff8c6fedr132,lpcdff8c6fedr133,lpcdff8c6fedr147,lpcdff8c6fedr148,lpcdff8c6fedr149,lpcdff8c6fedr150,lpcdff8c6fedr65,lpcdff8c6fedr151],[12,19904339460,11549720676,19941479436,260850435312,99149376688,32000,32000,1200,16837801956,130425265656,260850563312,1531103040,105823302888,359999836000,51432703485]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr6,lpcdff8c6fedr17,lpcdff8c6fedr146,lpcdff8c6fedr132,lpcdff8c6fedr133,lpcdff8c6fedr147,lpcdff8c6fedr148,lpcdff8c6fedr149,lpcdff8c6fedr150,lpcdff8c6fedr152,lpcdff8c6fedr65,lpcdff8c6fedr153],[12,19904339460,11549720676,19941479436,359999812000,32000,32000,1200,16837801956,130425265656,128000,1531103040,105823302888,260850435312,359999836000,13779905343]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr6,lpcdff8c6fedr132,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr154,lpcdff8c6fedr149,lpcdff8c6fedr155,lpcdff8c6fedr156,lpcdff8c6fedr157,lpcdff8c6fedr158,lpcdff8c6fedr159],[4,6634779820,3849906892,6647159812,120000012000,400,5612600652,8200654256,17144234495,510367680,130425281656,119999988000,43475104552,86950177104,86950145104]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr145,lpcdff8c6fedr6,lpcdff8c6fedr132,lpcdff8c6fedr133,lpcdff8c6fedr147,lpcdff8c6fedr148,lpcdff8c6fedr149,lpcdff8c6fedr150,lpcdff8c6fedr160,lpcdff8c6fedr65,lpcdff8c6fedr151],[4,6634779820,3849906892,6647159812,86950145104,33049802896,400,5612600652,43475088552,86950209104,510367680,35274434296,32000,119999988000,17144234495]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr6,lpcdff8c6fedr132,lpcdff8c6fedr133,lpcdff8c6fedr147,lpcdff8c6fedr148,lpcdff8c6fedr149,lpcdff8c6fedr150,lpcdff8c6fedr160,lpcdff8c6fedr152,lpcdff8c6fedr65,lpcdff8c6fedr153],[4,6634779820,3849906892,6647159812,119999948000,400,5612600652,43475088552,64000,510367680,35274434296,32000,86950145104,119999988000,4593301781]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr6,lpcdff8c6fedr132,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr161,lpcdff8c6fedr149,lpcdff8c6fedr162,lpcdff8c6fedr156,lpcdff8c6fedr158,lpcdff8c6fedr159,lpcdff8c6fedr163],[1,1658694955,962476723,1661789953,29999995000,100,1403150163,2050163564,8000,127591920,4593309781,25406671219,21737544276,4593301781,17144234495]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr145,lpcdff8c6fedr6,lpcdff8c6fedr17,lpcdff8c6fedr146,lpcdff8c6fedr132,lpcdff8c6fedr133,lpcdff8c6fedr148,lpcdff8c6fedr149,lpcdff8c6fedr65,lpcdff8c6fedr158,lpcdff8c6fedr152,lpcdff8c6fedr164],[3,4976084865,2887430169,4985369859,13779905343,76220047657,8000,8000,300,4209450489,13779937343,382775760,89999959000,52911651444,51432703485,6150490692]⟩]
private theorem lpcdff8c6fedk10:FQ.allOk 15 lpcdff8c6fedc10=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc11:List FQ.C:=[⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr166,lpcdff8c6fedr132,lpcdff8c6fedr167,lpcdff8c6fedr168,lpcdff8c6fedr137,lpcdff8c6fedr138,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr171],[4,6634779820,3849906892,6647159812,105126589070,308127002992,57786777552,19192769102,400,3562437088,13813254908,12504388370,165759090896,22012473997,510367680,2050163564]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr132,lpcdff8c6fedr172,lpcdff8c6fedr137,lpcdff8c6fedr138,lpcdff8c6fedr173,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr174,lpcdff8c6fedr171],[12,19904339460,11549720676,19941479436,294584458580,912599368752,258858822768,1200,14400600888,92472511752,414397743240,84189009780,80287170343,1531103040,3562437088,6150490692]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr166,lpcdff8c6fedr132,lpcdff8c6fedr175,lpcdff8c6fedr147,lpcdff8c6fedr176,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr174,lpcdff8c6fedr150,lpcdff8c6fedr177],[4,6634779820,3849906892,6647159812,18179661992,60583839308,30824170584,400,84189041780,43475088552,77595810684,41157644281,510367680,1870866884,35274434296,112252045040]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr132,lpcdff8c6fedr147,lpcdff8c6fedr137,lpcdff8c6fedr138,lpcdff8c6fedr178,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr179,lpcdff8c6fedr180],[4,6634779820,3849906892,6647159812,23701932640,53990640212,400,12650917968,30824170584,42094472890,126283578670,22448967441,510367680,4450263712,2806300326,28063003260]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr132,lpcdff8c6fedr167,lpcdff8c6fedr147,lpcdff8c6fedr138,lpcdff8c6fedr173,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr181],[4,6634779820,3849906892,6647159812,50513469868,113593937076,121341848036,400,5612600652,43475088552,56126038520,5612600652,5611165485,510367680,35274434296,75724975800]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr132,lpcdff8c6fedr175,lpcdff8c6fedr147,lpcdff8c6fedr138,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr182,lpcdff8c6fedr183],[4,6634779820,3849906892,6647159812,196441086820,242683752072,82053643472,400,28063003260,43475088552,168378051560,22448967441,510367680,35274434296,2806300326,25301835936]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr165,lpcdff8c6fedr132,lpcdff8c6fedr167,lpcdff8c6fedr147,lpcdff8c6fedr138,lpcdff8c6fedr173,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr184,lpcdff8c6fedr181],[28,46443458740,26949348244,46530118684,240000352000,306666348000,2800,26666656000,304325619864,266666784000,26666656000,14035061267,3572573760,246921040072,12621548564,555317927728]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr165,lpcdff8c6fedr166,lpcdff8c6fedr132,lpcdff8c6fedr175,lpcdff8c6fedr147,lpcdff8c6fedr137,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr185,lpcdff8c6fedr186],[4,6634779820,3849906892,6647159812,30243546570,53990624212,25882507950,400,56126022520,10470406658,33004681894,22448967441,510367680,2269752402,1403150963,1403149363]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr165,lpcdff8c6fedr132,lpcdff8c6fedr147,lpcdff8c6fedr138,lpcdff8c6fedr173,lpcdff8c6fedr178,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr187,lpcdff8c6fedr188],[4,6634779820,3849906892,6647159812,61067709154,104594312084,400,43475088552,7702837958,22540668612,53945535210,22448967441,510367680,35274434296,30824170584,2806300326]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr132,lpcdff8c6fedr175,lpcdff8c6fedr147,lpcdff8c6fedr137,lpcdff8c6fedr178,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr189],[4,6634779820,3849906892,6647159812,37417369680,23701996640,82053643472,400,18708668840,12650917968,30824170584,56126038520,22448967441,510367680,4450263712,467716721]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr132,lpcdff8c6fedr175,lpcdff8c6fedr147,lpcdff8c6fedr137,lpcdff8c6fedr178,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr190],[8,13269559640,7699813784,13294319624,74834739360,47403993280,164107286944,800,18708668840,25301835936,61648341168,149669414720,44897934882,1020735360,8900527424,467716721]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr132,lpcdff8c6fedr175,lpcdff8c6fedr134,lpcdff8c6fedr135,lpcdff8c6fedr176,lpcdff8c6fedr137,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr174,lpcdff8c6fedr191],[36,59713018380,34649162028,59824438308,718452028440,513978965168,3600,420945240900,73805888304,445795746816,56125614520,614173670376,173977719709,4593309120,5612597452,16837806756]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr132,lpcdff8c6fedr147,lpcdff8c6fedr176,lpcdff8c6fedr138,lpcdff8c6fedr173,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr187,lpcdff8c6fedr192],[4,6634779820,3849906892,6647159812,107891070420,93324041778,400,43475088552,11270270306,61648373168,22540668612,22448967441,510367680,35274434296,30824170584,2806300326]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr165,lpcdff8c6fedr132,lpcdff8c6fedr175,lpcdff8c6fedr147,lpcdff8c6fedr193,lpcdff8c6fedr138,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr194,lpcdff8c6fedr195],[20,33173899100,19249534460,33235799060,65013881420,347013627520,2000,583097145180,96657039780,241436805960,82835179720,112244837205,2551838400,55653768500,6325458984,7706042646]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr165,lpcdff8c6fedr166,lpcdff8c6fedr132,lpcdff8c6fedr175,lpcdff8c6fedr147,lpcdff8c6fedr138,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr196,lpcdff8c6fedr197],[100,165869495500,96247672300,166178995300,591065254780,1679812424240,1142132927160,10000,1073103744060,1086877213800,660093637880,561224186025,12759192000,881860857400,18576433128,51581075022]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr165,lpcdff8c6fedr166,lpcdff8c6fedr132,lpcdff8c6fedr147,lpcdff8c6fedr138,lpcdff8c6fedr178,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr194,lpcdff8c6fedr198],[44,72982578020,42348975812,73118757932,458962438940,818401068412,339065876424,4400,478225974072,250799399794,591091050006,246938641851,5614044480,388018777256,8418900978,22450402608]⟩]
private theorem lpcdff8c6fedk11:FQ.allOk 16 lpcdff8c6fedc11=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc12:List FQ.C:=[⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr165,lpcdff8c6fedr166,lpcdff8c6fedr132,lpcdff8c6fedr175,lpcdff8c6fedr147,lpcdff8c6fedr138,lpcdff8c6fedr178,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr199],[4,6634779820,3849906892,6647159812,25566371360,82053643472,30824170584,400,18708668840,43475088552,18973172264,37152866256,22448967441,510367680,35274434296,467716721]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr166,lpcdff8c6fedr132,lpcdff8c6fedr175,lpcdff8c6fedr147,lpcdff8c6fedr138,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr200],[8,13269559640,7699813784,13294319624,162855812912,223446140384,164107286944,61648341168,800,18708668840,86950177104,149669414720,44897934882,1020735360,70548868592,467716721]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr165,lpcdff8c6fedr132,lpcdff8c6fedr175,lpcdff8c6fedr147,lpcdff8c6fedr138,lpcdff8c6fedr178,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr201,lpcdff8c6fedr195],[20,33173899100,19249534460,33235799060,154104989480,410268217360,2000,519842555340,217375442760,171926287780,37418071620,112244837205,2551838400,176372171480,6325458984,7706042646]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr131,lpcdff8c6fedr165,lpcdff8c6fedr166,lpcdff8c6fedr132,lpcdff8c6fedr147,lpcdff8c6fedr138,lpcdff8c6fedr178,lpcdff8c6fedr169,lpcdff8c6fedr170,lpcdff8c6fedr150,lpcdff8c6fedr201,lpcdff8c6fedr198],[20,33173899100,19249534460,33235799060,172264945295,410268217360,154120852920,2000,217375442760,94865861320,326079347580,112244837205,2551838400,176372171480,4209450489,9822051141]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr145,lpcdff8c6fedr6,lpcdff8c6fedr132,lpcdff8c6fedr133,lpcdff8c6fedr202,lpcdff8c6fedr154,lpcdff8c6fedr149,lpcdff8c6fedr65,lpcdff8c6fedr171,lpcdff8c6fedr203,lpcdff8c6fedr204,lpcdff8c6fedr205],[20,33173899100,19249534460,33235799060,326063004140,339149368688,2000,6325458984,1304252816560,85721172475,2551838400,599999940000,21737544276,1086877373800,108687721380,45946905824]⟩,⟨[lpcdff8c6fedr129,lpcdff8c6fedr130,lpcdff8c6fedr143,lpcdff8c6fedr144,lpcdff8c6fedr145,lpcdff8c6fedr6,lpcdff8c6fedr132,lpcdff8c6fedr133,lpcdff8c6fedr172,lpcdff8c6fedr202,lpcdff8c6fedr149,lpcdff8c6fedr65,lpcdff8c6fedr171,lpcdff8c6fedr204,lpcdff8c6fedr152,lpcdff8c6fedr206],[20,33173899100,19249534460,33235799060,68899486715,544880182628,2000,23469693479,113219040850,275598746860,2551838400,599999940000,4593309781,22966548905,342884689900,22630032156]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr147,lpcdff8c6fedr208,lpcdff8c6fedr209,lpcdff8c6fedr210,lpcdff8c6fedr211,lpcdff8c6fedr212,lpcdff8c6fedr213,lpcdff8c6fedr214,lpcdff8c6fedr215,lpcdff8c6fedr216],[3,4976084865,12301077384,76030488066,300,4209450489,6150490692,26455825722,12486328788,3062180097,8000,38756815106,37989085014,2887430169,4985369859,382775760]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr217,lpcdff8c6fedr6,lpcdff8c6fedr36,lpcdff8c6fedr17,lpcdff8c6fedr146,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr209,lpcdff8c6fedr213,lpcdff8c6fedr218,lpcdff8c6fedr142,lpcdff8c6fedr219,lpcdff8c6fedr220,lpcdff8c6fedr158],[12,19904339460,11549720676,720000128000,352000,32000,32000,1200,16837801956,24601962768,360000188000,151956340056,3062196097,19941479436,1531103040,260850563312,260850531312]⟩]
private theorem lpcdff8c6fedk12:FQ.allOk 16 lpcdff8c6fedc12=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc13:List FQ.C:=[⟨[lpcdff8c6fedr207,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr145,lpcdff8c6fedr36,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr222,lpcdff8c6fedr172,lpcdff8c6fedr147,lpcdff8c6fedr223,lpcdff8c6fedr202,lpcdff8c6fedr224,lpcdff8c6fedr225,lpcdff8c6fedr209,lpcdff8c6fedr226,lpcdff8c6fedr227],[4,3849906892,6647159812,108446093886,30682600344,400,1019290871,4593309781,1649189877,8200654256,4593309781,55119749372,6634779820,93136542428,146089278563,510367680,68576937980]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr228,lpcdff8c6fedr17,lpcdff8c6fedr146,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr223,lpcdff8c6fedr224,lpcdff8c6fedr225,lpcdff8c6fedr209,lpcdff8c6fedr154,lpcdff8c6fedr226,lpcdff8c6fedr229],[20,19249534460,33235799060,57967360736,446431350432,115933601472,86950241104,86950241104,2000,28063003260,41003271280,144916961840,33173899100,301614458964,107282013744,20508531647,2551838400,260850563312]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr6,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr222,lpcdff8c6fedr147,lpcdff8c6fedr193,lpcdff8c6fedr223,lpcdff8c6fedr224,lpcdff8c6fedr225,lpcdff8c6fedr209,lpcdff8c6fedr230,lpcdff8c6fedr231,lpcdff8c6fedr232,lpcdff8c6fedr233],[8,7699813784,13294319624,309301188545,800,10204474605,1020726699,16401308512,138035557087,1020726699,13269559640,47959564625,100943692214,135994231689,33823215723,12248784388,1020735360]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr6,lpcdff8c6fedr165,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr147,lpcdff8c6fedr193,lpcdff8c6fedr225,lpcdff8c6fedr209,lpcdff8c6fedr210,lpcdff8c6fedr211,lpcdff8c6fedr141,lpcdff8c6fedr234,lpcdff8c6fedr235,lpcdff8c6fedr236,lpcdff8c6fedr237],[3,4976084865,61875651728,12300901384,300,4209450489,6150490692,52911651444,92436196642,24787406172,3062180097,8000,2887430169,4985369859,32606320414,382775760,32606320414]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr6,lpcdff8c6fedr165,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr147,lpcdff8c6fedr193,lpcdff8c6fedr225,lpcdff8c6fedr209,lpcdff8c6fedr210,lpcdff8c6fedr211,lpcdff8c6fedr238,lpcdff8c6fedr239,lpcdff8c6fedr142,lpcdff8c6fedr240,lpcdff8c6fedr237],[3,4976084865,61875651728,12300901384,300,4209450489,6150490692,52911651444,92436196642,24787406172,3062180097,8000,32606320414,2887430169,4985369859,382775760,32606320414]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr6,lpcdff8c6fedr165,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr147,lpcdff8c6fedr193,lpcdff8c6fedr225,lpcdff8c6fedr209,lpcdff8c6fedr210,lpcdff8c6fedr211,lpcdff8c6fedr241,lpcdff8c6fedr239,lpcdff8c6fedr242,lpcdff8c6fedr243,lpcdff8c6fedr237],[3,4976084865,61875651728,12300901384,300,4209450489,6150490692,52911651444,92436196642,24787406172,3062180097,8000,32606320414,2887430169,4985369859,382775760,32606320414]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr6,lpcdff8c6fedr165,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr147,lpcdff8c6fedr193,lpcdff8c6fedr224,lpcdff8c6fedr209,lpcdff8c6fedr210,lpcdff8c6fedr211,lpcdff8c6fedr244,lpcdff8c6fedr245,lpcdff8c6fedr246,lpcdff8c6fedr247,lpcdff8c6fedr237,lpcdff8c6fedr248],[3,61875651728,12300901384,300,4209450489,6150490692,52911651444,4976084865,24787406172,3062180097,8000,2887430169,4985369859,6133715163,382775760,32606320414,22819641586]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr147,lpcdff8c6fedr208,lpcdff8c6fedr209,lpcdff8c6fedr210,lpcdff8c6fedr211,lpcdff8c6fedr212,lpcdff8c6fedr245,lpcdff8c6fedr246,lpcdff8c6fedr247,lpcdff8c6fedr249,lpcdff8c6fedr250,lpcdff8c6fedr251],[3,12301077384,76030488066,300,4209450489,6150490692,26455825722,12486328788,3062180097,8000,38756815106,4985369859,6133715163,382775760,2887430169,6899248659,-4976084865]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr147,lpcdff8c6fedr208,lpcdff8c6fedr209,lpcdff8c6fedr210,lpcdff8c6fedr211,lpcdff8c6fedr212,lpcdff8c6fedr245,lpcdff8c6fedr247,lpcdff8c6fedr249,lpcdff8c6fedr250,lpcdff8c6fedr252,lpcdff8c6fedr253],[3,12301077384,76030488066,300,4209450489,6150490692,26455825722,12486328788,3062180097,8000,38756815106,4985369859,382775760,2887430169,6899248659,-4475020208,1658694955]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr6,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr147,lpcdff8c6fedr208,lpcdff8c6fedr209,lpcdff8c6fedr210,lpcdff8c6fedr211,lpcdff8c6fedr212,lpcdff8c6fedr245,lpcdff8c6fedr247,lpcdff8c6fedr237,lpcdff8c6fedr249,lpcdff8c6fedr250,lpcdff8c6fedr254,lpcdff8c6fedr255],[3,82181026758,300,4209450489,6150490692,26455825722,24787406172,3062180097,8000,32606276414,4985369859,382775760,3075269346,2887430169,3823979313,1157630298,4976084865]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr36,lpcdff8c6fedr228,lpcdff8c6fedr17,lpcdff8c6fedr146,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr223,lpcdff8c6fedr225,lpcdff8c6fedr209,lpcdff8c6fedr256,lpcdff8c6fedr257,lpcdff8c6fedr258,lpcdff8c6fedr141,lpcdff8c6fedr259],[12,19904339460,19941479436,438299385376,120000032000,153049886896,153049886896,1200,16837801956,24601962768,86950177104,261944078152,99149624688,252199355584,-206950209104,79587123545,11549720676,1531103040]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr228,lpcdff8c6fedr17,lpcdff8c6fedr146,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr135,lpcdff8c6fedr223,lpcdff8c6fedr225,lpcdff8c6fedr257,lpcdff8c6fedr260,lpcdff8c6fedr261],[20,33173899100,19249534460,33235799060,165249374480,339149336688,8651587728,86950241104,86950241104,2000,28063003260,41003271280,321846041232,252198975584,268440559864,-260850563312,48578754047,2551838400]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr228,lpcdff8c6fedr17,lpcdff8c6fedr146,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr135,lpcdff8c6fedr223,lpcdff8c6fedr225,lpcdff8c6fedr257,lpcdff8c6fedr262,lpcdff8c6fedr141,lpcdff8c6fedr234,lpcdff8c6fedr240],[20,33173899100,165249374480,339149336688,8651587728,86950241104,86950241104,2000,28063003260,41003271280,321846041232,252198975584,268440559864,-260850563312,48578754047,19249534460,33235799060,2551838400]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr217,lpcdff8c6fedr36,lpcdff8c6fedr228,lpcdff8c6fedr17,lpcdff8c6fedr146,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr223,lpcdff8c6fedr225,lpcdff8c6fedr263,lpcdff8c6fedr257,lpcdff8c6fedr218,lpcdff8c6fedr142,lpcdff8c6fedr219,lpcdff8c6fedr264],[4,6634779820,3849906892,28983468368,31016659632,59999980000,52000,400,5612600652,8200654256,28983392368,129347918648,29999964000,-90000016000,16020734699,6647159812,510367680,63049838896]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr217,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr17,lpcdff8c6fedr146,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr172,lpcdff8c6fedr193,lpcdff8c6fedr225,lpcdff8c6fedr257,lpcdff8c6fedr218,lpcdff8c6fedr142,lpcdff8c6fedr219,lpcdff8c6fedr265,lpcdff8c6fedr266],[20,33173899100,19249534460,165249374480,339149336688,86950241104,86950241104,2000,28063003260,182551909936,252198975584,268440559864,-260850563312,48578754047,33235799060,2551838400,41003271280,260850563312]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr6,lpcdff8c6fedr140,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr269,lpcdff8c6fedr270,lpcdff8c6fedr271,lpcdff8c6fedr124,lpcdff8c6fedr65,lpcdff8c6fedr158,lpcdff8c6fedr272],[4,6634779820,6647159812,389404843296,400,336756071120,724164255592,-55105279821,3849906892,510367680,5612600652,61112878156,14249748352,709323184460,119999988000,59323667288,308693067860]⟩]
private theorem lpcdff8c6fedk13:FQ.allOk 17 lpcdff8c6fedc13=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc14:List FQ.C:=[⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr140,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr269,lpcdff8c6fedr270,lpcdff8c6fedr271,lpcdff8c6fedr124,lpcdff8c6fedr65,lpcdff8c6fedr158,lpcdff8c6fedr274],[4,6634779820,6647159812,400,129801614432,336756071120,204957797864,-55105279821,3849906892,510367680,5612600652,190914492588,14249748352,60315112300,119999988000,59323667288,80711775436]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr165,lpcdff8c6fedr140,lpcdff8c6fedr222,lpcdff8c6fedr209,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr124,lpcdff8c6fedr65,lpcdff8c6fedr158,lpcdff8c6fedr275,lpcdff8c6fedr276],[1,1658694955,1661789953,3832033166,100,1403150163,9665618887,1403150163,15469328664,1307546297,962476723,127591920,18931243950,16502344947,21737544276,15434659793,2050163564]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr140,lpcdff8c6fedr222,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr270,lpcdff8c6fedr277,lpcdff8c6fedr124,lpcdff8c6fedr65,lpcdff8c6fedr158,lpcdff8c6fedr1],[12,19904339460,19941479436,1200,16837801956,61738639172,202053719472,309109222312,-30613423815,11549720676,1531103040,177726065816,24601962768,404900993216,359999964000,211646605776,347187742152]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr140,lpcdff8c6fedr209,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr277,lpcdff8c6fedr124,lpcdff8c6fedr65,lpcdff8c6fedr158,lpcdff8c6fedr278,lpcdff8c6fedr279],[12,19904339460,19941479436,1200,99149656688,32000,96000,151956404056,3062180097,11549720676,1531103040,24601962768,260850531312,260850307312,211646605776,16837801956,459149596688]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr140,lpcdff8c6fedr222,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr270,lpcdff8c6fedr124,lpcdff8c6fedr65,lpcdff8c6fedr158,lpcdff8c6fedr280,lpcdff8c6fedr1],[12,19904339460,19941479436,1200,16837801956,61738639172,202053719472,309109222312,-30613423815,11549720676,1531103040,177726065816,404900993216,359999964000,260850531312,24601962768,347187742152]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr140,lpcdff8c6fedr209,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr281,lpcdff8c6fedr124,lpcdff8c6fedr65,lpcdff8c6fedr158,lpcdff8c6fedr280,lpcdff8c6fedr279],[12,19904339460,19941479436,1200,99149656688,32000,96000,151956404056,3062180097,11549720676,1531103040,16837801956,260850531312,260850307312,260850531312,24601962768,459149596688]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr36,lpcdff8c6fedr140,lpcdff8c6fedr222,lpcdff8c6fedr209,lpcdff8c6fedr257,lpcdff8c6fedr282,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr269,lpcdff8c6fedr283,lpcdff8c6fedr158,lpcdff8c6fedr284],[8,13269559640,13294319624,614850949492,800,7124874176,854850925492,27626509816,214159110436,1013193688080,-244937536285,7699813784,1020735360,4100327128,332806445012,132897082928,766903880204]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr145,lpcdff8c6fedr140,lpcdff8c6fedr222,lpcdff8c6fedr209,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr269,lpcdff8c6fedr283,lpcdff8c6fedr158,lpcdff8c6fedr285,lpcdff8c6fedr286],[31,51419543605,51515488543,164045304873,3100,84601962768,929999907000,164045800873,720645480224,130945044572,29836778413,3955349520,15888767621,345772270810,514976196346,56993075336,1804504057603]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr36,lpcdff8c6fedr140,lpcdff8c6fedr209,lpcdff8c6fedr257,lpcdff8c6fedr282,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr269,lpcdff8c6fedr283,lpcdff8c6fedr158,lpcdff8c6fedr287,lpcdff8c6fedr284],[8,13269559640,13294319624,963969784116,800,1203969760116,20501635640,328157097252,1454935886992,-392778675437,7699813784,1020735360,4100327128,461054180180,132897082928,7124874176,1415267430220]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr6,lpcdff8c6fedr140,lpcdff8c6fedr222,lpcdff8c6fedr209,lpcdff8c6fedr257,lpcdff8c6fedr288,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr269,lpcdff8c6fedr283,lpcdff8c6fedr158,lpcdff8c6fedr286],[12,19904339460,19941479436,614850949492,1200,10687311264,304747200368,41439764724,13813190908,234835869504,30688729913,11549720676,1531103040,6150490692,164157810956,199345624392,442024317056]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr140,lpcdff8c6fedr222,lpcdff8c6fedr193,lpcdff8c6fedr209,lpcdff8c6fedr257,lpcdff8c6fedr282,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr269,lpcdff8c6fedr203,lpcdff8c6fedr289,lpcdff8c6fedr290],[20,33173899100,33235799060,2000,17812185440,380132326780,219867613220,69066274540,151945835988,999176459792,-133028915585,19249534460,2551838400,10250817820,47889619460,448564172428,318339707776]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr140,lpcdff8c6fedr222,lpcdff8c6fedr193,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr269,lpcdff8c6fedr203,lpcdff8c6fedr266,lpcdff8c6fedr286],[4,6634779820,6647159812,46863129804,107972313344,400,3562437088,119999988000,-15848578736,18954955880,18796134291,3849906892,510367680,2050163564,53551446536,29661833644,181607669632]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr140,lpcdff8c6fedr147,lpcdff8c6fedr209,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr150,lpcdff8c6fedr291,lpcdff8c6fedr292,lpcdff8c6fedr293],[20,33173899100,33235799060,6364667040048,2886658675888,2000,217375442760,2773755327600,2173754907600,4600770381960,-864398297545,19249534460,2551838400,176372171480,1304252976560,86950193104,145837382948]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr140,lpcdff8c6fedr147,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr150,lpcdff8c6fedr294,lpcdff8c6fedr292,lpcdff8c6fedr124,lpcdff8c6fedr65,lpcdff8c6fedr1],[20,33173899100,33235799060,2000,217375442760,18089291988,377921558732,936746516272,-135211382805,19249534460,2551838400,176372171480,183338666468,14031501630,337459519388,599999940000,43590884424]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr140,lpcdff8c6fedr147,lpcdff8c6fedr209,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr150,lpcdff8c6fedr294,lpcdff8c6fedr124,lpcdff8c6fedr65,lpcdff8c6fedr295,lpcdff8c6fedr279],[4,6634779820,6647159812,400,43475088552,33049858896,16000,50652145352,1020726699,3849906892,510367680,35274434296,16000,86950193104,86950129104,5612600652,153049870896]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr165,lpcdff8c6fedr140,lpcdff8c6fedr134,lpcdff8c6fedr209,lpcdff8c6fedr257,lpcdff8c6fedr288,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr292,lpcdff8c6fedr156,lpcdff8c6fedr296,lpcdff8c6fedr158],[12,19904339460,19941479436,93646434532,1200,24601962768,99149624688,137553880976,199202254144,427064102008,-81126829683,11549720676,1531103040,8418900978,-629605111796,53364871196,260850531312]⟩]
private theorem lpcdff8c6fedk14:FQ.allOk 17 lpcdff8c6fedc14=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc15:List FQ.C:=[⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr145,lpcdff8c6fedr140,lpcdff8c6fedr147,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr150,lpcdff8c6fedr297,lpcdff8c6fedr65,lpcdff8c6fedr298,lpcdff8c6fedr1],[12,19904339460,19941479436,53816277580,1200,130425265656,183790136852,505134154680,427064102008,-81126829683,11549720676,1531103040,105823302888,8418900978,528377983560,37952753904,208208176512]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr145,lpcdff8c6fedr140,lpcdff8c6fedr147,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr150,lpcdff8c6fedr299,lpcdff8c6fedr65,lpcdff8c6fedr300,lpcdff8c6fedr291,lpcdff8c6fedr301],[12,19904339460,19941479436,90443337070,1200,130425265656,137553880976,427064102008,-81126829683,11549720676,1531103040,105823302888,195999156682,356796866538,145837382948,199202254144,8418900978]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr145,lpcdff8c6fedr140,lpcdff8c6fedr147,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr282,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr150,lpcdff8c6fedr65,lpcdff8c6fedr302,lpcdff8c6fedr1],[12,19904339460,19941479436,15863523676,1200,130425265656,69931875140,125606615640,75905507808,427064102008,-81126829683,11549720676,1531103040,105823302888,528377983560,8418900978,246160930416]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr221,lpcdff8c6fedr131,lpcdff8c6fedr36,lpcdff8c6fedr140,lpcdff8c6fedr147,lpcdff8c6fedr209,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr267,lpcdff8c6fedr141,lpcdff8c6fedr268,lpcdff8c6fedr150,lpcdff8c6fedr303,lpcdff8c6fedr304],[12,19904339460,19941479436,130857591548,744618068160,1200,130425265656,1104618032160,370341409028,1102740725112,876072154168,-165315839463,11549720676,1531103040,105823302888,92472511752,16837801956]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr140,lpcdff8c6fedr222,lpcdff8c6fedr223,lpcdff8c6fedr209,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr288,lpcdff8c6fedr213,lpcdff8c6fedr305,lpcdff8c6fedr306,lpcdff8c6fedr307],[108,179139055140,103947486084,179473314924,3379978807536,2104171691024,10800,139239236220,741548322656,1921979068992,828888303660,1945860731464,463069850216,1943775308792,373928665407,13779927360,12300981384]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr140,lpcdff8c6fedr147,lpcdff8c6fedr209,lpcdff8c6fedr257,lpcdff8c6fedr288,lpcdff8c6fedr213,lpcdff8c6fedr305,lpcdff8c6fedr306,lpcdff8c6fedr150,lpcdff8c6fedr291,lpcdff8c6fedr292],[12,19904339460,11549720676,19941479436,522875369404,40281563336,1200,130425265656,205879367080,137553880976,145837382948,427064102008,81126829683,1531103040,105823302888,53364871196,8418900978]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr145,lpcdff8c6fedr140,lpcdff8c6fedr147,lpcdff8c6fedr193,lpcdff8c6fedr209,lpcdff8c6fedr257,lpcdff8c6fedr288,lpcdff8c6fedr282,lpcdff8c6fedr213,lpcdff8c6fedr305,lpcdff8c6fedr306,lpcdff8c6fedr150,lpcdff8c6fedr297],[12,19904339460,11549720676,19941479436,262024454092,1200,59248614224,142353302864,246160930416,-84189009780,34965937570,110871445378,427064102008,81126829683,1531103040,34646651456,8418900978]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr131,lpcdff8c6fedr36,lpcdff8c6fedr140,lpcdff8c6fedr147,lpcdff8c6fedr209,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr213,lpcdff8c6fedr305,lpcdff8c6fedr306,lpcdff8c6fedr150,lpcdff8c6fedr303,lpcdff8c6fedr304],[12,19904339460,11549720676,19941479436,130857591548,744618068160,1200,130425265656,1104618032160,370341409028,1102740725112,876072154168,165315839463,1531103040,105823302888,92472511752,16837801956]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr140,lpcdff8c6fedr222,lpcdff8c6fedr147,lpcdff8c6fedr223,lpcdff8c6fedr209,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr288,lpcdff8c6fedr213,lpcdff8c6fedr233,lpcdff8c6fedr308],[12,19904339460,11549720676,19941479436,472594276200,245186652136,1200,16837801956,24601962768,70548868592,172549958608,56562531964,115976529256,86077190216,157659270712,1531103040,30613423815]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr228,lpcdff8c6fedr17,lpcdff8c6fedr146,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr135,lpcdff8c6fedr223,lpcdff8c6fedr257,lpcdff8c6fedr309,lpcdff8c6fedr251,lpcdff8c6fedr310,lpcdff8c6fedr311],[20,19249534460,33235799060,165249374480,339149336688,8651587728,86950241104,86950241104,2000,28063003260,41003271280,321846041232,252198975584,-260850563312,-301614458964,-33173899100,2551838400,48578754047]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr221,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr228,lpcdff8c6fedr17,lpcdff8c6fedr146,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr135,lpcdff8c6fedr223,lpcdff8c6fedr257,lpcdff8c6fedr309,lpcdff8c6fedr251,lpcdff8c6fedr310,lpcdff8c6fedr312,lpcdff8c6fedr141],[20,33235799060,165249374480,339149336688,8651587728,86950241104,86950241104,2000,28063003260,41003271280,321846041232,252198975584,-260850563312,-301614458964,-33173899100,2551838400,48578754047,19249534460]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr145,lpcdff8c6fedr36,lpcdff8c6fedr140,lpcdff8c6fedr222,lpcdff8c6fedr223,lpcdff8c6fedr209,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr288,lpcdff8c6fedr309,lpcdff8c6fedr251,lpcdff8c6fedr310,lpcdff8c6fedr313,lpcdff8c6fedr307],[108,103947486084,179473314924,2104171691024,3379978807536,10800,139239236220,741548322656,4026150760016,828888303660,1945860731464,463069850216,1764636253652,-179139055140,13779927360,373928665407,12300981384]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr140,lpcdff8c6fedr147,lpcdff8c6fedr209,lpcdff8c6fedr257,lpcdff8c6fedr288,lpcdff8c6fedr309,lpcdff8c6fedr251,lpcdff8c6fedr310,lpcdff8c6fedr313,lpcdff8c6fedr150,lpcdff8c6fedr294,lpcdff8c6fedr292],[12,11549720676,19941479436,362780755816,93646434532,1200,130425265656,45784753492,137553880976,145837382948,407159762548,-19904339460,1531103040,81126829683,105823302888,53364871196,8418900978]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr145,lpcdff8c6fedr140,lpcdff8c6fedr147,lpcdff8c6fedr193,lpcdff8c6fedr209,lpcdff8c6fedr257,lpcdff8c6fedr288,lpcdff8c6fedr282,lpcdff8c6fedr309,lpcdff8c6fedr251,lpcdff8c6fedr310,lpcdff8c6fedr313,lpcdff8c6fedr150,lpcdff8c6fedr297],[12,11549720676,19941479436,262024454092,1200,59248614224,142353302864,246160930416,-84189009780,34965937570,110871445378,407159762548,-19904339460,1531103040,81126829683,34646651456,8418900978]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr131,lpcdff8c6fedr36,lpcdff8c6fedr140,lpcdff8c6fedr147,lpcdff8c6fedr209,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr309,lpcdff8c6fedr251,lpcdff8c6fedr310,lpcdff8c6fedr313,lpcdff8c6fedr150,lpcdff8c6fedr303,lpcdff8c6fedr304],[12,11549720676,19941479436,130857591548,744618068160,1200,130425265656,1104618032160,370341409028,1102740725112,856167814708,-19904339460,1531103040,165315839463,105823302888,92472511752,16837801956]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr228,lpcdff8c6fedr17,lpcdff8c6fedr146,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr135,lpcdff8c6fedr223,lpcdff8c6fedr257,lpcdff8c6fedr252,lpcdff8c6fedr253,lpcdff8c6fedr310,lpcdff8c6fedr314],[60,57748603380,99707397180,495748123440,1017448010064,25954763184,260850723312,260850723312,6000,84189009780,123009813840,965538123696,756596926752,-782551689936,-871669477792,33173899100,7655515200,145736262141]⟩]
private theorem lpcdff8c6fedk15:FQ.allOk 17 lpcdff8c6fedc15=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc16:List FQ.C:=[⟨[lpcdff8c6fedr207,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr135,lpcdff8c6fedr223,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr288,lpcdff8c6fedr252,lpcdff8c6fedr253,lpcdff8c6fedr310,lpcdff8c6fedr315,lpcdff8c6fedr141,lpcdff8c6fedr234],[84,768798518336,1836597418752,8400,117864613692,172213739376,224252764560,683402161248,74751145520,-459148724688,459149396688,-246494568544,46443458740,10717721280,21435260679,80848044732,139590356052]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr36,lpcdff8c6fedr165,lpcdff8c6fedr140,lpcdff8c6fedr222,lpcdff8c6fedr147,lpcdff8c6fedr223,lpcdff8c6fedr209,lpcdff8c6fedr273,lpcdff8c6fedr257,lpcdff8c6fedr288,lpcdff8c6fedr252,lpcdff8c6fedr253,lpcdff8c6fedr310,lpcdff8c6fedr316],[12,11549720676,19941479436,472594276200,245186652136,1200,16837801956,24601962768,70548868592,172549958608,56562531964,115976529256,86077190216,144389711072,6634779820,1531103040,30613423815]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr217,lpcdff8c6fedr221,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr36,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr222,lpcdff8c6fedr147,lpcdff8c6fedr223,lpcdff8c6fedr257,lpcdff8c6fedr288,lpcdff8c6fedr254,lpcdff8c6fedr255,lpcdff8c6fedr310],[48,46198882704,79765917744,402722858946,861514945610,435781959746,4800,61226847630,58599317811,6124360194,39808533261,321261686242,-315137326048,388630032376,22449291872,79617357840,6124412160]⟩]
private theorem lpcdff8c6fedk16:FQ.allOk 17 lpcdff8c6fedc16=true:=by decide +kernel
@[reducible] private noncomputable def lpcdff8c6fedc17:List FQ.C:=[⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr228,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr135,lpcdff8c6fedr223,lpcdff8c6fedr225,lpcdff8c6fedr210,lpcdff8c6fedr211,lpcdff8c6fedr141,lpcdff8c6fedr234,lpcdff8c6fedr317,lpcdff8c6fedr236,lpcdff8c6fedr318],[5,8293474775,41312343620,84787334172,2162896932,500,7015750815,10250817820,80461510308,63049743896,67110139966,5103633495,21737560276,4812383615,8308949765,16303160207,637959600,16303160207]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr228,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr135,lpcdff8c6fedr223,lpcdff8c6fedr225,lpcdff8c6fedr210,lpcdff8c6fedr211,lpcdff8c6fedr319,lpcdff8c6fedr239,lpcdff8c6fedr142,lpcdff8c6fedr240,lpcdff8c6fedr318],[5,8293474775,41312343620,84787334172,2162896932,500,7015750815,10250817820,80461510308,63049743896,67110139966,5103633495,21737560276,16303160207,4812383615,8308949765,637959600,16303160207]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr130,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr228,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr135,lpcdff8c6fedr223,lpcdff8c6fedr225,lpcdff8c6fedr210,lpcdff8c6fedr211,lpcdff8c6fedr320,lpcdff8c6fedr239,lpcdff8c6fedr242,lpcdff8c6fedr243,lpcdff8c6fedr318],[5,8293474775,41312343620,84787334172,2162896932,500,7015750815,10250817820,80461510308,63049743896,67110139966,5103633495,21737560276,16303160207,4812383615,8308949765,637959600,16303160207]⟩,⟨[lpcdff8c6fedr207,lpcdff8c6fedr131,lpcdff8c6fedr6,lpcdff8c6fedr228,lpcdff8c6fedr140,lpcdff8c6fedr133,lpcdff8c6fedr134,lpcdff8c6fedr135,lpcdff8c6fedr223,lpcdff8c6fedr224,lpcdff8c6fedr210,lpcdff8c6fedr211,lpcdff8c6fedr234,lpcdff8c6fedr321,lpcdff8c6fedr322,lpcdff8c6fedr246,lpcdff8c6fedr323,lpcdff8c6fedr318],[5,41312343620,84787334172,2162896932,500,7015750815,10250817820,80461510308,63049743896,8293474775,5103633495,21737560276,7971173,4812383615,8300978592,75403614741,637959600,16303160207]⟩]
private theorem lpcdff8c6fedk17:FQ.allOk 18 lpcdff8c6fedc17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x192:Rules53 .f 256 ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcdff8c6fedk10 0 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpcdff8c6fedk6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpcdff8c6fedk0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz t0 y0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcdff8c6fedk0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz um ezr erz az t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez t0 y0 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpcdff8c6fedk0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpcdff8c6fedk2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ezr erz hz.hw t0 y0 d1x0 d1x3 d2x0
     ·rcases step53 p (351) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·exact False.elim (FQ.f8 lpcdff8c6fedk6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.limit hz.hw t0 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor ut erz az t0 y0 d1x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz t0 y0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.pay.floor ut erz az t0 y0 d1x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr t0 y0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz ut erz az hz.hw t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ez erz az t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpcdff8c6fedk0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpcdff8c6fedk2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit ut uv erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz hz.hw t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpcdff8c6fedk0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpcdff8c6fedk2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit ut erz hz.hw t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz hz.hw t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lpcdff8c6fedk4 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcdff8c6fedk10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut kwz y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcdff8c6fedk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut kwz y0 d0x0 d2x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 lpcdff8c6fedk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos h.pay.pole.1 tf y0 d1x0 d3x0 d3x3 d3x5 ve
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact False.elim (FQ.f5 lpcdff8c6fedk3 0 h.q.he.2 h.q.hv.1 tf d1x1 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcdff8c6fedk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcdff8c6fedk10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d2x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (32) with d4x0|d4x0
       ·exact False.elim (FQ.f5 lpcdff8c6fedk3 1 tf d1x1 d3x0 ve d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcdff8c6fedk10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos h.pay.pole.1 kz y0 d1x1 d3x0 d3x5 ve d4x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpcdff8c6fedk0 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lpcdff8c6fedk4 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lpcdff8c6fedk1 0 d0x0 d2x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcdff8c6fedk10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos kwz y0 d0x1 d2x0 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lpcdff8c6fedk4 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases step53 T (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos uk tf y0 d0x1 d1x1 d2x0 d2x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos um uk y0 d0x1 d1x1 d2x2 d3x0 d4x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.pay.pos h.pay.floor um ut av uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 2 ζ h.q.hL h.q.hX h.q.hi h.cz h.pay.pos h.pay.floor ut uv av cm hg ie gr her hw z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpcdff8c6fedk17 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hg hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 3 ζ h.q.hc h.q.hi h.q.hv.2 h.cz h.pay.pos ut uv hg ie hk hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpcdff8c6fedk17 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 4 ζ h.q.hc h.q.hi h.q.hv.2 h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpcdff8c6fedk17 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 5 ζ h.q.hc h.q.hi h.q.hv.2 h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk12 6 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pos ut ur ie hk hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpcdff8c6fedk17 3 ζ h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av cm hk hs hX lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 6 ζ h.q.hi h.q.hv.2 h.cz h.pay.pos ut uv cm ie hk hs lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcdff8c6fedk0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 7 ζ h.q.he.1 h.q.hi h.cz h.pay.pos ut ur ie hk hs rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 8 ζ h.q.he.1 h.q.hi h.cz h.pay.pos ut ur ie hk hs rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 9 ζ h.q.hi h.cz h.pay.pos ut ur ie hk hs rv xmu y d0x0 d1x0 d1x1 d2x0 d2x1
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
   ·exact False.elim (FQ.f8 lpcdff8c6fedk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpcdff8c6fedk6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 10 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcdff8c6fedk12 7 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpcdff8c6fedk0 0 d0x0 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases splitGap53 h.modT (by decide) (87) with d3x0|d3x0
       ·rcases step53 r (170) with d4x0|d4x0
        ·exact False.elim (FQ.f6 lpcdff8c6fedk4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d4x0)
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 a (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk13 15 ζ h.q.hc h.q.hX h.q.hi h.cz high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 0 ζ h.q.hc h.q.hX h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
          ·exact False.elim (FQ.f6 lpcdff8c6fedk4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d6x2)
         ·exact False.elim (FQ.f1 lpcdff8c6fedk0 0 d0x0 d5x4)
       ·rcases step53 p (283) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lpcdff8c6fedk4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 T (355) with d8x0|d8x0
            ·rcases splitGap53 h.modT (by decide) (88) with d9x0|d9x0
             ·exact False.elim (FQ.f11 lpcdff8c6fedk9 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d1x1 d2x0 d4x0 d5x0 d9x0)
             ·exact False.elim (FQ.f2 lpcdff8c6fedk1 1 un d8x0 d9x0)
            ·rcases step53 k (212) with d9x0|d9x0
             ·exact False.elim (FQ.f8 lpcdff8c6fedk6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d9x0)
             ·rcases step53 i (0) with d10x0|d10x0
              ·exact False.elim (FQ.f8 lpcdff8c6fedk6 5 h.pay.floor high.eq high.w5 g0x0 wax0 d2x0 d4x0 d9x0 d10x0)
              ·rcases step53 T (359) with d11x0|d11x0
               ·rcases splitGap53 h.modT (by decide) (89) with d12x0|d12x0
                ·exact False.elim (FQ.f10 lpcdff8c6fedk8 0 h.q.he.2 un high.eq g0x0 wax0 d1x1 d2x0 d4x0 d9x0 d10x0 d12x0)
                ·exact False.elim (FQ.f2 lpcdff8c6fedk1 2 un d11x0 d12x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 1 ζ h.q.hc h.q.hX h.q.hv.2 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d5x0 d6x0 d7x0 d9x0 d11x0
           ·exact False.elim (FQ.f6 lpcdff8c6fedk4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d7x2)
          ·exact False.elim (FQ.f2 lpcdff8c6fedk1 3 un d3x0 d6x4)
        ·rcases step53 r (170) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lpcdff8c6fedk4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 T (352) with d8x0|d8x0
            ·rcases step53 p (286) with d9x0|d9x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·exact False.elim (FQ.f8 lpcdff8c6fedk6 6 h.pay.floor high.eq high.w5 g0x0 wax0 d2x0 d5x0 d9x0 d10x0)
              ·rcases step53 k (212) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lpcdff8c6fedk6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d11x0)
               ·exact False.elim (FQ.f10 lpcdff8c6fedk8 1 h.q.he.2 un high.eq g0x0 wax0 d1x1 d2x0 d8x0 d9x0 d10x0 d11x0)
             ·rcases step53 i (0) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 2 ζ h.q.hc h.q.hX h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d2x0 d3x0 d5x0 d6x0 d7x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 3 ζ h.q.hc h.q.hX h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d3x0 d5x0 d6x0 d7x0 d9x0 d10x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 4 ζ h.q.hc h.q.hX h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d2x0 d5x0 d6x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 5 ζ h.q.hc h.q.hX h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0
           ·exact False.elim (FQ.f6 lpcdff8c6fedk4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d7x2)
          ·exact False.elim (FQ.f2 lpcdff8c6fedk1 3 un d3x0 d6x4)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 p (304) with d4x0|d4x0
        ·rcases step53 T (340) with d5x0|d5x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact False.elim (FQ.f11 lpcdff8c6fedk9 1 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d4x0 d5x0 d6x0)
          ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0,d5x0,d6x0]
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 6 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 7 ζ h.q.hc h.q.hX h.q.he.2 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d6x0
        ·rcases step53 k (213) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 8 ζ h.q.hc h.q.hX h.q.hv.1 h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 9 ζ h.q.hc h.q.hX h.q.hi h.cz h.pay.floor ie high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d5x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lpcdff8c6fedk7 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d4x0 d5x0)
         ·rcases step53 r (172) with d6x0|d6x0
          ·exact False.elim (FQ.f7 lpcdff8c6fedk5 0 h.q.hv.1 ya hg ie lm d2x0 d5x0 d6x0)
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact False.elim (FQ.f7 lpcdff8c6fedk5 1 h.q.hv.1 ie high.w5 g0x0 wax0 d4x0 d6x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 10 ζ h.q.hc h.q.hX h.cz h.pay.floor uv ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d3x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d3x2 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
     ·exact False.elim (FQ.f6 lpcdff8c6fedk4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0)
     ·rcases step53 r (170) with d2x0|d2x0
      ·exact False.elim (FQ.f5 lpcdff8c6fedk3 2 h.q.ha hg high.eq d0x1 d1x0 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (798) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 12 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 13 ζ h.q.hc h.q.hX h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d2x0 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 14 ζ h.q.hc h.q.hX h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk14 15 ζ h.q.hc h.q.hX h.q.hv.2 h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact False.elim (FQ.f1 lpcdff8c6fedk0 1 d0x0 d2x0)
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 0 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·exact False.elim (FQ.f3 lpcdff8c6fedk2 1 h.q.he.2 d0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 1 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x1 d2x2 d2x3
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 2 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x3 d3x0
       ·exact False.elim (FQ.f3 lpcdff8c6fedk2 1 h.q.he.2 d0x1 d1x0 d3x0)
     ·exact False.elim (FQ.f6 lpcdff8c6fedk4 4 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut uv ie high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 9 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 10 ζ h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 12 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 13 ζ h.q.hL h.q.hX h.q.he.2 h.cz ut uv ie high.eq high.w2 high.w5 g0x0 g0x1 y d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 14 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 14 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk15 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk16 0 ζ h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk16 1 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpcdff8c6fedk16 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz h.pay.pos h.pay.pole.1 h.pay.floor ut av high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x192

section ProofsLocalPay72PriceProofF12863x370
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp41a49eb238r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp41a49eb238r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp41a49eb238r2:FQ.R:=.le (.mul (2) (.k 512)) (.v 0)
private noncomputable def lp41a49eb238r3:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def lp41a49eb238r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp41a49eb238r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp41a49eb238r6:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp41a49eb238r7:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def lp41a49eb238r8:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def lp41a49eb238r9:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def lp41a49eb238r10:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def lp41a49eb238r11:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp41a49eb238r12:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def lp41a49eb238r13:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 3))
private noncomputable def lp41a49eb238r14:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp41a49eb238r15:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp41a49eb238r16:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp41a49eb238r17:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp41a49eb238r18:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp41a49eb238r19:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp41a49eb238r20:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp41a49eb238r21:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 512))
private noncomputable def lp41a49eb238r22:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 63))
private noncomputable def lp41a49eb238r23:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def lp41a49eb238r24:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp41a49eb238r25:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 512))
private noncomputable def lp41a49eb238r26:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp41a49eb238r27:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp41a49eb238r28:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lp41a49eb238r29:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp41a49eb238r30:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp41a49eb238r31:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp41a49eb238r32:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp41a49eb238r33:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp41a49eb238r34:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp41a49eb238r35:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp41a49eb238r36:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp41a49eb238r37:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp41a49eb238r38:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp41a49eb238r39:FQ.R:=.le (.k 512) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp41a49eb238r40:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp41a49eb238r41:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp41a49eb238r42:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp41a49eb238r43:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp41a49eb238r44:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def lp41a49eb238r45:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp41a49eb238r46:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp41a49eb238r47:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 512))
private noncomputable def lp41a49eb238r48:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def lp41a49eb238r49:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp41a49eb238r50:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp41a49eb238r51:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def lp41a49eb238r52:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp41a49eb238r53:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 512))
private noncomputable def lp41a49eb238r54:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 178))
private noncomputable def lp41a49eb238r55:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp41a49eb238r56:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp41a49eb238r57:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp41a49eb238r58:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 512))
private noncomputable def lp41a49eb238r59:FQ.R:=.le (.v 8) (.k 358)
private noncomputable def lp41a49eb238r60:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp41a49eb238r61:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (26893981675) (.sub (.v 0) (.v 1))) (.mul (26893981675) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (5907655557) (.v 3))) (.mul (18570138087) (.sub (.v 4) (.v 5)))) (.mul (-24477777644) (.v 6))) (.mul (-1902237604) (.sub (.v 7) (.v 5)))) (.mul (4024781671) (.v 8))) (.mul (544476655) (.v 9))) (.mul (871413285) (.v 10))) (.mul (100) (.v 11))) (.mul (992536122) (.v 12))) (.mul (510505875) (.v 13))) (.mul (237779700) (.v 14))) (.k 0)
private noncomputable def lp41a49eb238r62:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp41a49eb238r63:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp41a49eb238r64:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp41a49eb238r65:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp41a49eb238r66:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp41a49eb238r67:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp41a49eb238r68:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp41a49eb238r69:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp41a49eb238r70:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp41a49eb238r71:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp41a49eb238r72:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp41a49eb238r73:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp41a49eb238r74:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp41a49eb238r75:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def lp41a49eb238r76:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def lp41a49eb238r77:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp41a49eb238r78:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp41a49eb238r79:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp41a49eb238r80:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp41a49eb238r81:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp41a49eb238r82:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp41a49eb238r83:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp41a49eb238r84:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.neg (.k 2)))
private noncomputable def lp41a49eb238r85:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp41a49eb238r86:FQ.R:=.le (.mul (512) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp41a49eb238r87:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp41a49eb238r88:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lp41a49eb238r89:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp41a49eb238r90:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp41a49eb238r91:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp41a49eb238r92:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp41a49eb238r93:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp41a49eb238r94:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp41a49eb238r95:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp41a49eb238r96:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp41a49eb238r97:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp41a49eb238r98:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp41a49eb238r99:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp41a49eb238r100:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp41a49eb238r101:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp41a49eb238r102:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp41a49eb238r103:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp41a49eb238r104:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp41a49eb238r105:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp41a49eb238r106:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp41a49eb238r107:FQ.R:=.le (.k 512) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp41a49eb238r108:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp41a49eb238r109:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp41a49eb238r110:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp41a49eb238r111:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp41a49eb238r112:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp41a49eb238r113:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp41a49eb238r114:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp41a49eb238r115:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp41a49eb238r116:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp41a49eb238r117:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp41a49eb238r118:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp41a49eb238r119:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp41a49eb238r120:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp41a49eb238r121:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp41a49eb238r122:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp41a49eb238r123:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp41a49eb238r124:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp41a49eb238r125:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp41a49eb238r126:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp41a49eb238r127:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp41a49eb238r128:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp41a49eb238r129:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp41a49eb238r130:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp41a49eb238r131:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp41a49eb238r132:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lp41a49eb238r133:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp41a49eb238r134:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp41a49eb238r135:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp41a49eb238r136:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp41a49eb238r137:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp41a49eb238r138:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp41a49eb238r139:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lp41a49eb238r140:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 3))
private noncomputable def lp41a49eb238r141:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (26893981675) (.sub (.v 0) (.v 1))) (.mul (26893981675) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (5907655557) (.v 3))) (.mul (18570138087) (.sub (.v 4) (.v 5)))) (.mul (-24477777644) (.v 6))) (.mul (-1902237604) (.sub (.v 7) (.v 5)))) (.mul (4024781671) (.v 8))) (.mul (5000) (.v 6))) (.mul (544476655) (.v 9))) (.mul (871413285) (.v 10))) (.mul (-12635047128) (.v 11))) (.mul (100) (.v 12))) (.mul (992536122) (.v 13))) (.mul (510505875) (.v 14))) (.mul (237779700) (.v 15))) (.k 0)
private noncomputable def lp41a49eb238r142:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def lp41a49eb238r143:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def lp41a49eb238r144:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp41a49eb238r145:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def lp41a49eb238r146:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def lp41a49eb238r147:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 512))) (.v 15)
private noncomputable def lp41a49eb238r148:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp41a49eb238r149:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp41a49eb238r150:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp41a49eb238r151:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def lp41a49eb238r152:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp41a49eb238r153:FQ.R:=.le (.mul (-15) (.k 512)) (.v 15)
private noncomputable def lp41a49eb238r154:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp41a49eb238r155:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def lp41a49eb238r156:FQ.R:=.le (.mul (4) (.k 512)) (.v 13)
private noncomputable def lp41a49eb238r157:FQ.R:=.le (.mul (3) (.k 512)) (.v 14)
private noncomputable def lp41a49eb238r158:FQ.R:=.le (.mul (30) (.k 512)) (.v 15)
private noncomputable def lp41a49eb238r159:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp41a49eb238r160:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp41a49eb238r161:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp41a49eb238r162:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp41a49eb238r163:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def lp41a49eb238r164:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def lp41a49eb238r165:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def lp41a49eb238r166:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp41a49eb238r167:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp41a49eb238r168:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp41a49eb238r169:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp41a49eb238r170:FQ.R:=.le (.neg (.k 512)) (.v 14)
private noncomputable def lp41a49eb238r171:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def lp41a49eb238r172:FQ.R:=.le (.mul (-10) (.k 512)) (.v 15)
private noncomputable def lp41a49eb238r173:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp41a49eb238r174:FQ.R:=.le (.v 16) (.mul (2) (.k 512))
private noncomputable def lp41a49eb238r175:FQ.R:=.le (.mul (2) (.k 512)) (.v 13)
private noncomputable def lp41a49eb238r176:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def lp41a49eb238r177:FQ.R:=.le (.v 16) (.mul (3) (.k 512))
private noncomputable def lp41a49eb238r178:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def lp41a49eb238r179:FQ.R:=.le (.mul (6) (.k 512)) (.v 15)
private noncomputable def lp41a49eb238r180:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp41a49eb238r181:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def lp41a49eb238r182:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp41a49eb238r183:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def lp41a49eb238r184:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp41a49eb238r185:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lp41a49eb238r186:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp41a49eb238r187:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp41a49eb238r188:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp41a49eb238r189:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp41a49eb238r190:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def lp41a49eb238r191:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp41a49eb238r192:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def lp41a49eb238r193:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp41a49eb238r194:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp41a49eb238r195:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp41a49eb238r196:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def lp41a49eb238r197:FQ.R:=.le (.mul (0) (.k 512)) (.v 15)
private noncomputable def lp41a49eb238r198:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def lp41a49eb238r199:FQ.R:=.le (.mul (-13) (.k 512)) (.v 15)
private noncomputable def lp41a49eb238r200:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def lp41a49eb238r201:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp41a49eb238r202:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp41a49eb238r203:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp41a49eb238r204:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp41a49eb238r205:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp41a49eb238r206:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp41a49eb238r207:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def lp41a49eb238r208:FQ.R:=.le (.mul (-12) (.k 512)) (.v 15)
private noncomputable def lp41a49eb238r209:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp41a49eb238r210:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp41a49eb238r211:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp41a49eb238r212:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp41a49eb238r213:FQ.R:=.le (.v 9) (.k 1653)
private noncomputable def lp41a49eb238r214:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def lp41a49eb238r215:FQ.R:=.le (.v 3) (.k 426)
private noncomputable def lp41a49eb238r216:FQ.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def lp41a49eb238r217:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp41a49eb238r218:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp41a49eb238r219:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp41a49eb238r220:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp41a49eb238r221:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp41a49eb238r222:FQ.R:=.le (.mul (-9) (.k 512)) (.v 15)
private noncomputable def lp41a49eb238r223:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp41a49eb238r224:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def lp41a49eb238r225:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def lp41a49eb238r226:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def lp41a49eb238r227:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def lp41a49eb238r228:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp41a49eb238r229:FQ.R:=.le (.v 17) (.mul (2) (.k 512))
private noncomputable def lp41a49eb238r230:FQ.R:=.le (.v 17) (.mul (3) (.k 512))
private noncomputable def lp41a49eb238r231:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def lp41a49eb238r232:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp41a49eb238r233:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp41a49eb238c0:List FQ.C:=[⟨[lp41a49eb238r0,lp41a49eb238r1],[1,1]⟩,⟨[lp41a49eb238r1,lp41a49eb238r0],[1,1]⟩,⟨[lp41a49eb238r2,lp41a49eb238r3],[1,1]⟩]
private theorem lp41a49eb238k0:FQ.allOk 1 lp41a49eb238c0=true:=by decide +kernel
@[reducible] private noncomputable def lp41a49eb238c1:List FQ.C:=[⟨[lp41a49eb238r0,lp41a49eb238r4,lp41a49eb238r5],[1,2,1]⟩,⟨[lp41a49eb238r6,lp41a49eb238r7,lp41a49eb238r8],[2,1,1]⟩,⟨[lp41a49eb238r9,lp41a49eb238r10,lp41a49eb238r11],[2,1,1]⟩,⟨[lp41a49eb238r6,lp41a49eb238r12,lp41a49eb238r13],[2,1,1]⟩,⟨[lp41a49eb238r6,lp41a49eb238r14,lp41a49eb238r15],[1,1,1]⟩]
private theorem lp41a49eb238k1:FQ.allOk 2 lp41a49eb238c1=true:=by decide +kernel
@[reducible] private noncomputable def lp41a49eb238c2:List FQ.C:=[⟨[lp41a49eb238r16,lp41a49eb238r17],[1,1]⟩]
private theorem lp41a49eb238k2:FQ.allOk 3 lp41a49eb238c2=true:=by decide +kernel
@[reducible] private noncomputable def lp41a49eb238c3:List FQ.C:=[⟨[lp41a49eb238r18,lp41a49eb238r19,lp41a49eb238r20,lp41a49eb238r21,lp41a49eb238r22],[4,4,4,1,4]⟩,⟨[lp41a49eb238r6,lp41a49eb238r23,lp41a49eb238r24,lp41a49eb238r25,lp41a49eb238r26,lp41a49eb238r27,lp41a49eb238r28],[10,12,-6,1,-6,2,10]⟩,⟨[lp41a49eb238r6,lp41a49eb238r29,lp41a49eb238r30,lp41a49eb238r31,lp41a49eb238r32,lp41a49eb238r33],[2,1,1,1,-3,1]⟩]
private theorem lp41a49eb238k3:FQ.allOk 6 lp41a49eb238c3=true:=by decide +kernel
@[reducible] private noncomputable def lp41a49eb238c4:List FQ.C:=[⟨[lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r34,lp41a49eb238r35,lp41a49eb238r36,lp41a49eb238r37,lp41a49eb238r38,lp41a49eb238r39,lp41a49eb238r40],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp41a49eb238r18,lp41a49eb238r41,lp41a49eb238r42,lp41a49eb238r35,lp41a49eb238r43,lp41a49eb238r44,lp41a49eb238r45,lp41a49eb238r46,lp41a49eb238r47],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp41a49eb238r18,lp41a49eb238r41,lp41a49eb238r42,lp41a49eb238r35,lp41a49eb238r43,lp41a49eb238r44,lp41a49eb238r45,lp41a49eb238r46,lp41a49eb238r48],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp41a49eb238k4:FQ.allOk 8 lp41a49eb238c4=true:=by decide +kernel
@[reducible] private noncomputable def lp41a49eb238c5:List FQ.C:=[⟨[lp41a49eb238r6,lp41a49eb238r29,lp41a49eb238r34,lp41a49eb238r35,lp41a49eb238r49,lp41a49eb238r50,lp41a49eb238r51,lp41a49eb238r52,lp41a49eb238r53,lp41a49eb238r54],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r42,lp41a49eb238r55,lp41a49eb238r44,lp41a49eb238r56,lp41a49eb238r57,lp41a49eb238r58,lp41a49eb238r59,lp41a49eb238r60],[14,6,2,2,12,6,-6,1,16,6]⟩]
private theorem lp41a49eb238k5:FQ.allOk 9 lp41a49eb238c5=true:=by decide +kernel
@[reducible] private noncomputable def lp41a49eb238c6:List FQ.C:=[⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r64,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r67,lp41a49eb238r68,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r71,lp41a49eb238r72,lp41a49eb238r73,lp41a49eb238r74],[1,4024781671,9606293370,8000,8000,100,544476655,871413285,7190121339,9477795144,7190113339,7809869161,-5907639557,992536122,510505875,237779700]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r64,lp41a49eb238r65,lp41a49eb238r78,lp41a49eb238r79,lp41a49eb238r80,lp41a49eb238r81,lp41a49eb238r82,lp41a49eb238r83,lp41a49eb238r84],[4,16099126684,3970144488,2042023500,40390267864,67185594836,400,2177906620,33335800966,57520842712,31239572644,66671601932,951118800,29850147826,8107831287]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r64,lp41a49eb238r65,lp41a49eb238r78,lp41a49eb238r82,lp41a49eb238r83,lp41a49eb238r85,lp41a49eb238r86,lp41a49eb238r87],[12,48297380052,11910433464,6126070500,62478953288,229009062168,31239572644,31239572644,1200,6533719860,100007402898,2853356400,89550443478,231254378440,33490100749,235041673424]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r18,lp41a49eb238r64,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r88,lp41a49eb238r82,lp41a49eb238r89,lp41a49eb238r90,lp41a49eb238r91,lp41a49eb238r92,lp41a49eb238r93],[4,16099126684,3970144488,2042023500,107575926700,400,2177906620,3485653140,8107831287,951118800,115627189220,119999988000,48955587288,66671601932,97911110576]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r18,lp41a49eb238r64,lp41a49eb238r65,lp41a49eb238r78,lp41a49eb238r82,lp41a49eb238r83,lp41a49eb238r85,lp41a49eb238r86,lp41a49eb238r94,lp41a49eb238r95,lp41a49eb238r87],[4,16099126684,3970144488,2042023500,107575926700,400,2177906620,33335800966,951118800,29850147826,97911110576,16369946357,31239572644,64000,119999924000]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r18,lp41a49eb238r64,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r80,lp41a49eb238r88,lp41a49eb238r82,lp41a49eb238r95,lp41a49eb238r90,lp41a49eb238r92,lp41a49eb238r93],[4,16099126684,3970144488,2042023500,76336354056,400,2177906620,3485653140,31239572644,8107831287,951118800,66671601932,-9150759220,66671601932,97911110576]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r96,lp41a49eb238r64,lp41a49eb238r65,lp41a49eb238r81,lp41a49eb238r82,lp41a49eb238r87,lp41a49eb238r92,lp41a49eb238r97,lp41a49eb238r84],[4,16099126684,3970144488,2042023500,97911110576,9664752124,31239572644,400,2177906620,66671601932,951118800,119999988000,59700295652,3485653140,8107831287]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r64,lp41a49eb238r65,lp41a49eb238r82,lp41a49eb238r87,lp41a49eb238r92,lp41a49eb238r85,lp41a49eb238r97,lp41a49eb238r86],[12,48297380052,11910433464,6126070500,62478953288,229009062168,31239572644,31239572644,1200,6533719860,2853356400,235041673424,179100886956,231254378440,10456959420,33490100749]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r64,lp41a49eb238r65,lp41a49eb238r98,lp41a49eb238r88,lp41a49eb238r82,lp41a49eb238r87,lp41a49eb238r99,lp41a49eb238r89,lp41a49eb238r100],[4,16099126684,3970144488,2042023500,97911110576,9664752124,400,2177906620,97911174576,8107831287,951118800,119999988000,38210878924,66671601932,3485653140]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r64,lp41a49eb238r65,lp41a49eb238r101,lp41a49eb238r98,lp41a49eb238r81,lp41a49eb238r82,lp41a49eb238r87,lp41a49eb238r102,lp41a49eb238r84],[4,16099126684,3970144488,2042023500,97911110576,9664752124,400,2177906620,28460723008,31239572644,66671601932,951118800,119999988000,3485653140,8107831287]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r64,lp41a49eb238r65,lp41a49eb238r101,lp41a49eb238r98,lp41a49eb238r82,lp41a49eb238r87,lp41a49eb238r85,lp41a49eb238r102,lp41a49eb238r86],[1,4024781671,992536122,510505875,7809877161,19084088514,100,544476655,7115180752,7809893161,237779700,29999997000,16667900483,871413285,2140017299]⟩]
private theorem lp41a49eb238k6:FQ.allOk 15 lp41a49eb238c6=true:=by decide +kernel
@[reducible] private noncomputable def lp41a49eb238c7:List FQ.C:=[⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r104,lp41a49eb238r105,lp41a49eb238r106,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r109],[4,16099126684,3970144488,2042023500,17737952618,105634578628,23533967991,400,1306493335,5663559760,9700181231,10783213670,99202289764,8674705877,951118800,871413285]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r79,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r110,lp41a49eb238r111,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r112,lp41a49eb238r109],[12,48297380052,11910433464,6126070500,186004071209,47741403573,1200,2255296347,86936203623,184938165808,32668599300,78687344924,31250090971,2853356400,1306493335,2614239855]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r66,lp41a49eb238r67,lp41a49eb238r79,lp41a49eb238r69,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r112,lp41a49eb238r114],[6,24148690026,5955216732,3063035250,28760720912,9551349108,600,95862257916,5228479710,34670204298,45322374804,67338803598,34960052027,1426678200,1088953310,112196557566]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r18,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r115,lp41a49eb238r116],[4,16099126684,3970144488,2042023500,4110427218,8821248836,51374488288,44892535732,400,33335800966,96576771244,8237119457,951118800,29850147826,1088953310,10889533100]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r118],[4,16099126684,3970144488,2042023500,53113326168,53442772552,2068284264,23113469532,400,10889533100,33335800966,96576771244,8237119457,951118800,29850147826,1088953310]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r119,lp41a49eb238r120],[20,80495633420,19850722440,10210117500,52425172760,153001895180,2000,64789086820,84876800030,81802204800,244410351580,41185597285,4755594000,67448534330,517071066,4927695484]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r121,lp41a49eb238r122],[4,16099126684,3970144488,2042023500,20444726868,9884640152,2068284264,28558236082,400,33335800966,63908171944,8237119457,951118800,29850147826,16334299650,1088953310]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r66,lp41a49eb238r67,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r123],[12,48297380052,11910433464,6126070500,108895523000,233671936248,6204852792,1200,21779066200,10456959420,69340408596,134677607196,159055916532,24711358371,2853356400,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r66,lp41a49eb238r67,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r124],[24,96594760104,23820866928,12252141000,261349178400,554460137296,12409705584,2400,21779066200,20913918840,138680817192,269355214392,361669965464,49422716742,5706712800,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r18,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r70,lp41a49eb238r111,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r125,lp41a49eb238r116],[4,16099126684,3970144488,2042023500,27426082024,8821248836,44892535732,400,33335800966,70889527100,25687244144,8237119457,951118800,29850147826,1088953310,10889533100]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r117,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r70,lp41a49eb238r111,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r118],[4,16099126684,3970144488,2042023500,26391939892,2068284264,23113469532,400,10889533100,33335800966,69855384968,26721386276,8237119457,951118800,29850147826,1088953310]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r126,lp41a49eb238r119,lp41a49eb238r120],[20,80495633420,19850722440,10210117500,179214481560,2000,64789086820,111089386410,55589618420,244410351580,41185597285,4755594000,93661120710,26212586380,517071066,4927695484]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r64,lp41a49eb238r66,lp41a49eb238r67,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r111,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r121,lp41a49eb238r127,lp41a49eb238r122],[20,80495633420,19850722440,10210117500,59414546650,2000,17428265700,3931457760,168644733710,131355236290,177844202110,41185597285,4755594000,66159366270,517071066,4927695484]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r117,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r126,lp41a49eb238r123],[12,48297380052,11910433464,6126070500,6204852792,116835968124,1200,21779066200,82165763826,17841639072,159055916532,24711358371,2853356400,71708804406,7940445124,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r126,lp41a49eb238r124],[24,96594760104,23820866928,12252141000,15749708512,12409705584,269355214392,2400,21779066200,200014805796,361669965464,49422716742,5706712800,179100886956,8006035992,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r18,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r126,lp41a49eb238r128,lp41a49eb238r116],[4,16099126684,3970144488,2042023500,8821248836,59690246776,400,26354445810,6981355156,53018638844,8237119457,951118800,22868792670,5242517276,1088953310,10889533100]⟩]
private theorem lp41a49eb238k7:FQ.allOk 16 lp41a49eb238c7=true:=by decide +kernel
@[reducible] private noncomputable def lp41a49eb238c8:List FQ.C:=[⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r117,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r126,lp41a49eb238r120],[4,16099126684,3970144488,2042023500,2068284264,38945322708,400,10889533100,27388587942,5947213024,53018638844,8237119457,951118800,23902934802,6276659408,1088953310]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r121,lp41a49eb238r127,lp41a49eb238r122],[20,80495633420,19850722440,10210117500,68614015050,18398936800,168644733710,2000,166679004830,309199438400,41185597285,4755594000,149250739130,66159366270,517071066,4927695484]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r18,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r105,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r127,lp41a49eb238r126,lp41a49eb238r129],[220,885451967620,218357946840,112311292500,205914479740,2579318924840,22000,1519308071110,209440654680,3195279342660,453041570135,52311534000,1327597148410,26455538447,385709366635,33436893603]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r117,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r126,lp41a49eb238r130],[12,48297380052,11910433464,6126070500,6204852792,116835968124,1200,21779066200,82165763826,17841639072,159055916532,24711358371,2853356400,71708804406,7940445124,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r126,lp41a49eb238r131],[24,96594760104,23820866928,12252141000,15749708512,12409705584,269355214392,2400,21779066200,200014805796,361669965464,49422716742,5706712800,179100886956,8006035992,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r18,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r111,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r132,lp41a49eb238r125],[4,16099126684,3970144488,2042023500,27426082024,8821248836,400,10222331434,23113469532,47776057568,48800713676,8237119457,951118800,6736678294,10889533100,1088953310]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r18,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r132,lp41a49eb238r128],[4,16099126684,3970144488,2042023500,8821248836,10485034552,32668663300,400,21111928534,12223872432,53018638844,8237119457,951118800,17626275394,10889533100,1088953310]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r133,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r121,lp41a49eb238r127,lp41a49eb238r129],[20,80495633420,19850722440,10210117500,18398936800,199139851510,30495117800,2000,166679004830,309199438400,41185597285,4755594000,149250739130,5169130670,2041826956,3402939594]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r18,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r132,lp41a49eb238r130],[12,48297380052,11910433464,6126070500,15574213408,9676037456,108895523000,1200,74225318702,25782084196,159055916532,24711358371,2853356400,63768359282,21779066200,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r68,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r132,lp41a49eb238r131],[24,96594760104,23820866928,12252141000,1363324624,3340002928,259985853776,2400,195330125488,9369360616,361669965464,49422716742,5706712800,174416206648,21779066200,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r134,lp41a49eb238r78,lp41a49eb238r79,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r121,lp41a49eb238r135],[4,16099126684,3970144488,2042023500,9884640152,2068348264,400,26489887818,33335800966,2068284264,63908171944,8237119457,951118800,29850147826,16334299650,1088953310]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r18,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r125,lp41a49eb238r116],[4,16099126684,3970144488,2042023500,53113326168,8821248836,51374488288,44892535732,400,33335800966,96576771244,8237119457,951118800,29850147826,1088953310,10889533100]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r79,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r118],[4,16099126684,3970144488,2042023500,55181610432,53442772552,23113469532,400,10889533100,33335800966,2068284264,96576771244,8237119457,951118800,29850147826,1088953310]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r42,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r66,lp41a49eb238r67,lp41a49eb238r79,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r111,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r120],[4,16099126684,3970144488,2042023500,8416750288,400,10889533100,3485653140,23113469532,2068284264,44892535732,18281691280,34736947564,8237119457,951118800,1088953310]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r18,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r136,lp41a49eb238r122],[44,177090393524,43671589368,22462258500,45214699398,9917472396,20642716168,493817893052,4400,366693810626,670321292084,90608314027,10462306800,328351626086,3266859930,8711626480]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r123],[12,48297380052,11910433464,6126070500,15880890248,6204852792,108895523000,1200,21779066200,74225318702,25782084196,159055916532,24711358371,2853356400,63768359282,544476655]⟩]
private theorem lp41a49eb238k8:FQ.allOk 16 lp41a49eb238c8=true:=by decide +kernel
@[reducible] private noncomputable def lp41a49eb238c9:List FQ.C:=[⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r124],[24,96594760104,23820866928,12252141000,31761780496,12409705584,261349178400,2400,21779066200,192008769804,8006035992,361669965464,49422716742,5706712800,171094850964,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r18,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r128,lp41a49eb238r116],[4,16099126684,3970144488,2042023500,8821248836,10485034552,54447729500,400,21111928534,12223872432,53018638844,8237119457,951118800,17626275394,1088953310,10889533100]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r79,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r111,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r118],[4,16099126684,3970144488,2042023500,28460224156,400,10889533100,10222331434,2068284264,23113469532,46741915436,49834855808,8237119457,951118800,6736678294,1088953310]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r79,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r120],[4,16099126684,3970144488,2042023500,8416750288,34736947564,400,10889533100,23180212798,2068284264,10155588168,53018638844,8237119457,951118800,19694559658,1088953310]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r79,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r123],[12,48297380052,11910433464,6126070500,3471184664,115100375792,1200,21779066200,80430171494,6204852792,19577231404,159055916532,24711358371,2853356400,69973212074,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r79,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r124],[24,96594760104,23820866928,12252141000,4403669592,15749708512,269355214392,2400,21779066200,200014805796,12409705584,361669965464,49422716742,5706712800,179100886956,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r18,lp41a49eb238r42,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r136,lp41a49eb238r129],[44,177090393524,43671589368,22462258500,45214699398,9917472396,20642716168,493817893052,4400,366693810626,670321292084,90608314027,10462306800,328351626086,3266859930,8711626480]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r130],[12,48297380052,11910433464,6126070500,15880890248,6204852792,108895523000,1200,21779066200,74225318702,25782084196,159055916532,24711358371,2853356400,63768359282,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r79,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r131],[24,96594760104,23820866928,12252141000,15749708512,4403669592,269355214392,2400,21779066200,200014805796,8006035992,361669965464,49422716742,5706712800,179100886956,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r64,lp41a49eb238r66,lp41a49eb238r67,lp41a49eb238r79,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r111,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r137,lp41a49eb238r122],[4,16099126684,3970144488,2042023500,2869821371,400,3485653140,23113469532,2068284264,44892535732,14073316136,49834855808,8237119457,951118800,326685993,762267317]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r42,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r66,lp41a49eb238r67,lp41a49eb238r79,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r111,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r123],[12,48297380052,11910433464,6126070500,3471184664,1200,21779066200,10456959420,69340408596,6204852792,134677607196,43955540740,115100375792,24711358371,2853356400,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r42,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r66,lp41a49eb238r67,lp41a49eb238r79,lp41a49eb238r69,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r124],[24,96594760104,23820866928,12252141000,273758883984,554460137296,2400,21779066200,20913918840,138680817192,12409705584,269355214392,361669965464,49422716742,5706712800,544476655]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r113,lp41a49eb238r78,lp41a49eb238r79,lp41a49eb238r70,lp41a49eb238r111,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r118],[4,16099126684,3970144488,2042023500,28460224156,23113469532,400,10889533100,33335800966,2068284264,69855384968,26721386276,8237119457,951118800,29850147826,1088953310]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r137,lp41a49eb238r122],[4,16099126684,3970144488,2042023500,5743857183,9884640152,2068284264,44892535732,400,33335800966,63908171944,8237119457,951118800,29850147826,326685993,762267317]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r103,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r49,lp41a49eb238r64,lp41a49eb238r78,lp41a49eb238r70,lp41a49eb238r107,lp41a49eb238r108,lp41a49eb238r83,lp41a49eb238r137,lp41a49eb238r129],[4,16099126684,3970144488,2042023500,5743857183,9884640152,2068284264,44892535732,400,33335800966,63908171944,8237119457,951118800,29850147826,326685993,762267317]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r64,lp41a49eb238r98,lp41a49eb238r88,lp41a49eb238r82,lp41a49eb238r87,lp41a49eb238r109,lp41a49eb238r99,lp41a49eb238r138,lp41a49eb238r89,lp41a49eb238r139],[4,16099126684,3970144488,2042023500,87021577476,27088005084,400,185027439376,8107831287,951118800,119999988000,2177906620,140134903644,10889533100,23113469532,5225973340]⟩]
private theorem lp41a49eb238k9:FQ.allOk 16 lp41a49eb238c9=true:=by decide +kernel
@[reducible] private noncomputable def lp41a49eb238c10:List FQ.C:=[⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r64,lp41a49eb238r101,lp41a49eb238r81,lp41a49eb238r82,lp41a49eb238r87,lp41a49eb238r109,lp41a49eb238r138,lp41a49eb238r94,lp41a49eb238r140,lp41a49eb238r84],[4,16099126684,3970144488,2042023500,87021577476,27088005084,400,55344482412,185027439376,951118800,119999988000,2177906620,10889533100,161913969844,5225973340,8107831287]⟩,⟨[lp41a49eb238r61,lp41a49eb238r62,lp41a49eb238r75,lp41a49eb238r76,lp41a49eb238r18,lp41a49eb238r64,lp41a49eb238r101,lp41a49eb238r81,lp41a49eb238r82,lp41a49eb238r87,lp41a49eb238r109,lp41a49eb238r138,lp41a49eb238r85,lp41a49eb238r94,lp41a49eb238r140,lp41a49eb238r86],[2,8049563342,1985072244,1021011750,57054791280,200,27672241206,49002930950,475559400,59999994000,1088953310,5444766550,43510788738,80956984922,2612986670,6823781541]⟩,⟨[lp41a49eb238r141,lp41a49eb238r142,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r117,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r67,lp41a49eb238r144,lp41a49eb238r145,lp41a49eb238r146,lp41a49eb238r88,lp41a49eb238r147,lp41a49eb238r148],[12,11910433464,6126070500,293733271728,2245316272,31239572644,31239572644,1200,6533719860,10456959420,32781551356,232796357152,48297380052,359185571396,82137088471,2853356400,231254378440]⟩,⟨[lp41a49eb238r141,lp41a49eb238r142,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r117,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r101,lp41a49eb238r145,lp41a49eb238r146,lp41a49eb238r88,lp41a49eb238r147,lp41a49eb238r149,lp41a49eb238r87,lp41a49eb238r148],[12,11910433464,6126070500,293733271728,2245316272,31239572644,31239572644,1200,6533719860,200014805796,48297380052,359185571396,82137088471,2853356400,10456959420,232796357152,231254378440]⟩,⟨[lp41a49eb238r141,lp41a49eb238r142,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r117,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r78,lp41a49eb238r144,lp41a49eb238r145,lp41a49eb238r150,lp41a49eb238r151,lp41a49eb238r152,lp41a49eb238r153],[12,11910433464,6126070500,165802078772,284949848636,55940786468,31239572644,31239572644,1200,6533719860,10456959420,179100886956,48297380052,103323185484,127931192956,2103180349,2853356400]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r18,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r134,lp41a49eb238r98,lp41a49eb238r68,lp41a49eb238r154,lp41a49eb238r155,lp41a49eb238r156,lp41a49eb238r157,lp41a49eb238r158,lp41a49eb238r87,lp41a49eb238r159],[1,4024781671,10226081192,100,544476655,871413285,7809893161,21000,16667879483,-5907634557,12635047128,992536122,510505875,237779700,29999997000,7809872161]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r77,lp41a49eb238r42,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r134,lp41a49eb238r160,lp41a49eb238r155,lp41a49eb238r156,lp41a49eb238r157,lp41a49eb238r158,lp41a49eb238r161,lp41a49eb238r92],[6,24148690026,107575800700,35151871400,17722966671,17722966671,600,3266859930,5228479710,39290835164,36064996679,75810282768,5955216732,3063035250,1426678200,114504531084,100007402898]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r98,lp41a49eb238r106,lp41a49eb238r154,lp41a49eb238r155,lp41a49eb238r156,lp41a49eb238r157,lp41a49eb238r158,lp41a49eb238r87,lp41a49eb238r99,lp41a49eb238r149],[1,4024781671,24477772644,2416188031,100,544476655,7809893161,16667900483,1902237604,12635047128,992536122,510505875,237779700,29999997000,24477793644,871413285]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r154,lp41a49eb238r155,lp41a49eb238r156,lp41a49eb238r157,lp41a49eb238r158,lp41a49eb238r90,lp41a49eb238r92,lp41a49eb238r162],[3,12074345013,15619723322,57252265542,7809893161,7809893161,300,1633429965,2614239855,-2103180349,37905141384,2977608366,1531517625,713339100,58760418356,50003701449,57813594610]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r142,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r155,lp41a49eb238r163,lp41a49eb238r74,lp41a49eb238r164,lp41a49eb238r165,lp41a49eb238r92,lp41a49eb238r87],[12,48297380052,11910433464,293733271728,229009062168,31239572644,31239572644,1200,6533719860,10456959420,151620565536,-2103180349,6126070500,2853356400,231254378440,200014805796,235041673424]⟩]
private theorem lp41a49eb238k10:FQ.allOk 16 lp41a49eb238c10=true:=by decide +kernel
@[reducible] private noncomputable def lp41a49eb238c11:List FQ.C:=[⟨[lp41a49eb238r141,lp41a49eb238r142,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r67,lp41a49eb238r144,lp41a49eb238r166,lp41a49eb238r145,lp41a49eb238r146,lp41a49eb238r147,lp41a49eb238r167,lp41a49eb238r168],[5,4962680610,2552529375,122388863220,21391185386,24179855518,24179855518,500,2722383275,4357066425,36921262011,19790462179,33490100749,20123908355,105007187083,1188898500,40539156435,33490100749]⟩,⟨[lp41a49eb238r141,lp41a49eb238r142,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r169,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r78,lp41a49eb238r166,lp41a49eb238r145,lp41a49eb238r146,lp41a49eb238r88,lp41a49eb238r147,lp41a49eb238r83,lp41a49eb238r168],[4,3970144488,2042023500,97911090576,30085478368,29571485464,25830149444,25830149444,400,2177906620,8316715630,16679390224,16099126684,58060689548,8107831287,951118800,4831062490,46250875688]⟩,⟨[lp41a49eb238r141,lp41a49eb238r142,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r169,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r166,lp41a49eb238r145,lp41a49eb238r146,lp41a49eb238r147,lp41a49eb238r149,lp41a49eb238r87,lp41a49eb238r167,lp41a49eb238r168],[15,14888041830,7657588125,367166589660,64173556158,17130799832,72539566554,72539566554,1500,8167149825,83339502415,60371725065,315021561249,3566695500,13071199275,76502186369,121617469305,100470302247]⟩,⟨[lp41a49eb238r141,lp41a49eb238r142,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r42,lp41a49eb238r169,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r166,lp41a49eb238r145,lp41a49eb238r146,lp41a49eb238r88,lp41a49eb238r147,lp41a49eb238r149,lp41a49eb238r168],[12,11910433464,6126070500,293733271728,90256435104,16633431260,72081025132,77490448332,77490448332,1200,6533719860,66671601932,48297380052,174182068644,24323493861,2853356400,10456959420,138752627064]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r117,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r78,lp41a49eb238r144,lp41a49eb238r146,lp41a49eb238r154,lp41a49eb238r73,lp41a49eb238r170,lp41a49eb238r171,lp41a49eb238r172,lp41a49eb238r173],[3,12074345013,73433317932,13423867549,13985196617,7809893161,7809893161,300,1633429965,2614239855,44775221739,77722047836,-2103180349,2977608366,1531517625,28906797305,713339100,28906797305]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r117,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r78,lp41a49eb238r144,lp41a49eb238r146,lp41a49eb238r154,lp41a49eb238r174,lp41a49eb238r175,lp41a49eb238r74,lp41a49eb238r176,lp41a49eb238r173],[3,12074345013,73433317932,13423867549,13985196617,7809893161,7809893161,300,1633429965,2614239855,44775221739,77722047836,-2103180349,28906797305,2977608366,1531517625,713339100,28906797305]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r117,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r78,lp41a49eb238r144,lp41a49eb238r146,lp41a49eb238r154,lp41a49eb238r177,lp41a49eb238r175,lp41a49eb238r178,lp41a49eb238r179,lp41a49eb238r173],[3,12074345013,73433317932,13423867549,13985196617,7809893161,7809893161,300,1633429965,2614239855,44775221739,77722047836,-2103180349,28906797305,2977608366,1531517625,713339100,28906797305]⟩,⟨[lp41a49eb238r141,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r78,lp41a49eb238r144,lp41a49eb238r145,lp41a49eb238r180,lp41a49eb238r154,lp41a49eb238r181,lp41a49eb238r182,lp41a49eb238r183,lp41a49eb238r184,lp41a49eb238r173,lp41a49eb238r185],[3,87418514549,13423867549,7809893161,7809893161,300,1633429965,2614239855,44775221739,12074345013,13985196617,-2103180349,2977608366,1531517625,6472489593,713339100,28906797305,20830975814]⟩,⟨[lp41a49eb238r141,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r78,lp41a49eb238r144,lp41a49eb238r68,lp41a49eb238r154,lp41a49eb238r186,lp41a49eb238r182,lp41a49eb238r183,lp41a49eb238r184,lp41a49eb238r187,lp41a49eb238r188,lp41a49eb238r189],[3,39552653731,23371601341,7809893161,7809893161,300,1633429965,2614239855,10894557538,33880664201,-2103180349,23932930409,1531517625,6472489593,713339100,2977608366,5098213125,-12074345013]⟩,⟨[lp41a49eb238r141,lp41a49eb238r18,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r134,lp41a49eb238r98,lp41a49eb238r68,lp41a49eb238r154,lp41a49eb238r182,lp41a49eb238r184,lp41a49eb238r187,lp41a49eb238r188,lp41a49eb238r190,lp41a49eb238r191,lp41a49eb238r87,lp41a49eb238r159],[3,30678243576,300,1633429965,2614239855,23429679483,63000,50003638449,-17722903671,1531517625,713339100,2977608366,5098213125,-2447707922,4024781671,89999991000,23429616483]⟩,⟨[lp41a49eb238r141,lp41a49eb238r77,lp41a49eb238r42,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r134,lp41a49eb238r160,lp41a49eb238r182,lp41a49eb238r184,lp41a49eb238r187,lp41a49eb238r188,lp41a49eb238r190,lp41a49eb238r191,lp41a49eb238r161,lp41a49eb238r92],[6,107575800700,35151871400,17722966671,17722966671,600,3266859930,5228479710,39290835164,36064996679,3063035250,1426678200,5955216732,10196426250,-4895415844,8049563342,114504531084,100007402898]⟩,⟨[lp41a49eb238r141,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r98,lp41a49eb238r106,lp41a49eb238r154,lp41a49eb238r182,lp41a49eb238r184,lp41a49eb238r187,lp41a49eb238r188,lp41a49eb238r190,lp41a49eb238r191,lp41a49eb238r87,lp41a49eb238r99,lp41a49eb238r149],[3,73433317932,7248564093,300,1633429965,23429679483,50003701449,5706712812,1531517625,713339100,2977608366,5098213125,-2447707922,4024781671,89999991000,73433380932,2614239855]⟩,⟨[lp41a49eb238r141,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r154,lp41a49eb238r182,lp41a49eb238r184,lp41a49eb238r187,lp41a49eb238r188,lp41a49eb238r190,lp41a49eb238r191,lp41a49eb238r90,lp41a49eb238r92,lp41a49eb238r162],[3,15619723322,57252265542,7809893161,7809893161,300,1633429965,2614239855,-2103180349,1531517625,713339100,2977608366,5098213125,-2447707922,4024781671,58760418356,50003701449,57813594610]⟩,⟨[lp41a49eb238r141,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r78,lp41a49eb238r144,lp41a49eb238r68,lp41a49eb238r145,lp41a49eb238r154,lp41a49eb238r186,lp41a49eb238r182,lp41a49eb238r184,lp41a49eb238r187,lp41a49eb238r188,lp41a49eb238r192],[3,39552653731,23371601341,7809893161,7809893161,300,1633429965,2614239855,10894557538,33880664201,5601855420,-2103180349,23932930409,1531517625,713339100,2977608366,5098213125,6472489593]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r42,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r78,lp41a49eb238r166,lp41a49eb238r146,lp41a49eb238r193,lp41a49eb238r194,lp41a49eb238r195,lp41a49eb238r196,lp41a49eb238r73,lp41a49eb238r197],[84,338081660364,42882493500,1491562478520,157267704396,1129411769284,270922132,8400,45736039020,73198715940,417902069564,903601027528,564570423576,56020518460,-982472493140,158359906157,83373034248,19973494800]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r142,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r42,lp41a49eb238r29,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r78,lp41a49eb238r166,lp41a49eb238r146,lp41a49eb238r193,lp41a49eb238r195,lp41a49eb238r198,lp41a49eb238r199],[4,16099126684,3970144488,2042023500,72080941132,4255328924,3741336020,51660298888,400,2177906620,780941540,2704711600,20420726244,41961562864,25830149444,-46250875688,7007419165,951118800]⟩]
private theorem lp41a49eb238k11:FQ.allOk 17 lp41a49eb238c11=true:=by decide +kernel
@[reducible] private noncomputable def lp41a49eb238c12:List FQ.C:=[⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r42,lp41a49eb238r29,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r78,lp41a49eb238r166,lp41a49eb238r146,lp41a49eb238r193,lp41a49eb238r195,lp41a49eb238r200,lp41a49eb238r73,lp41a49eb238r170,lp41a49eb238r176],[4,16099126684,72080941132,4255328924,3741336020,51660298888,400,2177906620,780941540,2704711600,20420726244,41961562864,25830149444,-46250875688,7007419165,3970144488,2042023500,951118800]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r142,lp41a49eb238r18,lp41a49eb238r72,lp41a49eb238r66,lp41a49eb238r201,lp41a49eb238r180,lp41a49eb238r195,lp41a49eb238r155,lp41a49eb238r163,lp41a49eb238r74,lp41a49eb238r164,lp41a49eb238r92,lp41a49eb238r90,lp41a49eb238r202,lp41a49eb238r203],[4,16099126684,3970144488,117036517144,400,3485653140,2177906620,76975695664,57374452084,165289092680,-10263468797,2042023500,951118800,66671601932,43024292336,55196545464,172708879620]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r142,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r101,lp41a49eb238r144,lp41a49eb238r146,lp41a49eb238r195,lp41a49eb238r163,lp41a49eb238r74,lp41a49eb238r164,lp41a49eb238r149,lp41a49eb238r204],[4,16099126684,3970144488,97911090576,30085478368,25830149444,25830149444,400,2177906620,49992211708,16679390224,41961562864,-46250875688,7007419165,2042023500,951118800,3485653140,46250875688]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r117,lp41a49eb238r72,lp41a49eb238r201,lp41a49eb238r144,lp41a49eb238r166,lp41a49eb238r205,lp41a49eb238r195,lp41a49eb238r206,lp41a49eb238r155,lp41a49eb238r207,lp41a49eb238r73,lp41a49eb238r208,lp41a49eb238r209],[36,144892140156,18378211500,571673364829,5698000820,3600,11758440015,89702212521,143971669739,258554412515,682663605646,210157002230,785971257840,-155112975693,35731300392,8560069200,7842719565]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r143,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r72,lp41a49eb238r78,lp41a49eb238r195,lp41a49eb238r155,lp41a49eb238r207,lp41a49eb238r73,lp41a49eb238r208,lp41a49eb238r83,lp41a49eb238r210,lp41a49eb238r211,lp41a49eb238r212,lp41a49eb238r213],[60,241486900260,30630352500,12361151824404,12359126436104,6000,500037014490,6406150913880,13570404655440,-2557356480975,59552167320,14266782000,447752217390,2135384057960,1802025208300,246874164762,461079730224]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r143,lp41a49eb238r169,lp41a49eb238r72,lp41a49eb238r78,lp41a49eb238r205,lp41a49eb238r206,lp41a49eb238r155,lp41a49eb238r207,lp41a49eb238r73,lp41a49eb238r208,lp41a49eb238r83,lp41a49eb238r211,lp41a49eb238r214,lp41a49eb238r87,lp41a49eb238r215],[4,16099126684,2042023500,54706417088,400,33335800966,2300348720,5064138684,41338793632,-11315139799,3970144488,951118800,29850147826,47805370928,2177906620,51938062336,21629936968]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r169,lp41a49eb238r72,lp41a49eb238r78,lp41a49eb238r195,lp41a49eb238r155,lp41a49eb238r207,lp41a49eb238r73,lp41a49eb238r208,lp41a49eb238r83,lp41a49eb238r211,lp41a49eb238r212,lp41a49eb238r87,lp41a49eb238r216],[8,32198253368,4084047000,72142405792,75812479572,800,66671601932,7806474308,116693325640,-13607115289,7940288976,1902237600,59700295652,61839887680,2177906620,178160088320,79949048100]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r72,lp41a49eb238r66,lp41a49eb238r195,lp41a49eb238r206,lp41a49eb238r155,lp41a49eb238r207,lp41a49eb238r73,lp41a49eb238r208,lp41a49eb238r212,lp41a49eb238r90,lp41a49eb238r202,lp41a49eb238r92],[4,16099126684,2042023500,97911090576,4270261140,400,3485653140,17228078504,57569626540,84996345520,-16797188657,3970144488,951118800,1088953310,-110278518160,6338545404,66671601932]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r169,lp41a49eb238r72,lp41a49eb238r78,lp41a49eb238r205,lp41a49eb238r195,lp41a49eb238r155,lp41a49eb238r207,lp41a49eb238r73,lp41a49eb238r208,lp41a49eb238r83,lp41a49eb238r217,lp41a49eb238r218,lp41a49eb238r87],[4,16099126684,2042023500,122232405151,11556734766,400,33335800966,39674346370,96576771244,84996345520,-16797188657,3970144488,951118800,29850147826,6812509515,1088953310,148591563715]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r143,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r72,lp41a49eb238r78,lp41a49eb238r180,lp41a49eb238r205,lp41a49eb238r195,lp41a49eb238r155,lp41a49eb238r207,lp41a49eb238r73,lp41a49eb238r208,lp41a49eb238r83,lp41a49eb238r219,lp41a49eb238r220],[12,48297380052,6126070500,176908897584,193806223508,1200,100007402898,343102638076,240809508208,620419516728,429221566160,-83060165271,11910433464,2853356400,89550443478,134677607196,6533719860]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r42,lp41a49eb238r72,lp41a49eb238r78,lp41a49eb238r180,lp41a49eb238r205,lp41a49eb238r195,lp41a49eb238r155,lp41a49eb238r207,lp41a49eb238r73,lp41a49eb238r208,lp41a49eb238r83,lp41a49eb238r219,lp41a49eb238r220],[12,48297380052,6126070500,193806223508,176908897584,1200,100007402898,536908861584,240809508208,620419516728,429221566160,-83060165271,11910433464,2853356400,89550443478,134677607196,6533719860]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r142,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r72,lp41a49eb238r66,lp41a49eb238r201,lp41a49eb238r166,lp41a49eb238r205,lp41a49eb238r195,lp41a49eb238r206,lp41a49eb238r155,lp41a49eb238r221,lp41a49eb238r222],[12,48297380052,11910433464,6126070500,227647193164,33167060664,112078773884,1200,10456959420,6533719860,66671601932,59552358704,118519194040,53604162212,150449518800,30790406391,2853356400]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r142,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r42,lp41a49eb238r117,lp41a49eb238r72,lp41a49eb238r66,lp41a49eb238r201,lp41a49eb238r166,lp41a49eb238r205,lp41a49eb238r195,lp41a49eb238r206,lp41a49eb238r155,lp41a49eb238r153,lp41a49eb238r223],[12,48297380052,11910433464,6126070500,227647193164,33167060664,112078773884,1200,10456959420,6533719860,66671601932,59552358704,118519194040,53604162212,150449518800,2853356400,30790406391]⟩,⟨[lp41a49eb238r141,lp41a49eb238r142,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r78,lp41a49eb238r166,lp41a49eb238r205,lp41a49eb238r193,lp41a49eb238r195,lp41a49eb238r206,lp41a49eb238r224,lp41a49eb238r189,lp41a49eb238r225],[42,41686517124,21441246750,849341746166,333380554602,248121533394,4200,22868019510,16617892215,19981465755,220029629592,54663938185,124060766697,-180098581734,135931794405,-217221767014,-169040830182,9986747400]⟩,⟨[lp41a49eb238r141,lp41a49eb238r142,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r78,lp41a49eb238r166,lp41a49eb238r205,lp41a49eb238r193,lp41a49eb238r195,lp41a49eb238r206,lp41a49eb238r190,lp41a49eb238r191,lp41a49eb238r225],[42,41686517124,21441246750,849341746166,333380554602,248121533394,4200,22868019510,16617892215,19981465755,220029629592,54663938185,124060766697,-180098581734,135931794405,-160874823620,56346943394,9986747400]⟩,⟨[lp41a49eb238r141,lp41a49eb238r142,lp41a49eb238r143,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r29,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r78,lp41a49eb238r166,lp41a49eb238r205,lp41a49eb238r193,lp41a49eb238r195,lp41a49eb238r206,lp41a49eb238r226,lp41a49eb238r192,lp41a49eb238r225],[42,41686517124,21441246750,849341746166,333380554602,248121533394,4200,22868019510,16617892215,19981465755,220029629592,54663938185,124060766697,-180098581734,135931794405,48180936832,169040830182,9986747400]⟩]
private theorem lp41a49eb238k12:FQ.allOk 17 lp41a49eb238c12=true:=by decide +kernel
@[reducible] private noncomputable def lp41a49eb238c13:List FQ.C:=[⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r42,lp41a49eb238r169,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r166,lp41a49eb238r146,lp41a49eb238r154,lp41a49eb238r73,lp41a49eb238r170,lp41a49eb238r227,lp41a49eb238r172,lp41a49eb238r228],[6,24148690026,146866635864,45128217552,8316715630,36040512566,38745224166,38745224166,600,3266859930,5228479710,33335800966,62942344296,42044514990,5955216732,3063035250,17344078383,1426678200,17344078383]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r42,lp41a49eb238r169,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r166,lp41a49eb238r146,lp41a49eb238r154,lp41a49eb238r229,lp41a49eb238r175,lp41a49eb238r74,lp41a49eb238r176,lp41a49eb238r228],[6,24148690026,146866635864,45128217552,8316715630,36040512566,38745224166,38745224166,600,3266859930,5228479710,33335800966,62942344296,42044514990,17344078383,5955216732,3063035250,1426678200,17344078383]⟩,⟨[lp41a49eb238r141,lp41a49eb238r62,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r42,lp41a49eb238r169,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r166,lp41a49eb238r146,lp41a49eb238r154,lp41a49eb238r230,lp41a49eb238r175,lp41a49eb238r178,lp41a49eb238r179,lp41a49eb238r228],[6,24148690026,146866635864,45128217552,8316715630,36040512566,38745224166,38745224166,600,3266859930,5228479710,33335800966,62942344296,42044514990,17344078383,5955216732,3063035250,1426678200,17344078383]⟩,⟨[lp41a49eb238r141,lp41a49eb238r77,lp41a49eb238r18,lp41a49eb238r169,lp41a49eb238r29,lp41a49eb238r63,lp41a49eb238r72,lp41a49eb238r65,lp41a49eb238r66,lp41a49eb238r67,lp41a49eb238r166,lp41a49eb238r68,lp41a49eb238r145,lp41a49eb238r160,lp41a49eb238r231,lp41a49eb238r232,lp41a49eb238r183,lp41a49eb238r233,lp41a49eb238r228],[6,138917066524,41948389816,33227831120,17722966671,17722966671,600,3266859930,5228479710,2078388866,31378740808,7949569340,24148690026,19432343627,5955216732,3063035250,77551551114,1426678200,16151642982]⟩]
private theorem lp41a49eb238k13:FQ.allOk 18 lp41a49eb238c13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x370:Rules53 .f 512 ⟨26893981675,26893981675,-29999997000,5907655557,18570138087,-24477777644,-1902237604,0,4024781671,5000,544476655,871413285,-12635047128,100,992536122,510505875,237779700⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp41a49eb238k6 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp41a49eb238k4 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp41a49eb238k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.pay.floor av ur ezr erz t0 y0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp41a49eb238k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz ez ezr erz az hz.hw t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp41a49eb238k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp41a49eb238k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d2x0
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp41a49eb238k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp41a49eb238k2 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp41a49eb238k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp41a49eb238k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp41a49eb238k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp41a49eb238k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.cz ut erz hz.hw t0 y0 d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw t0 y0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d1x2 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp41a49eb238k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp41a49eb238k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw t0 y0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d1x2 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.cz ut av erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0 d3x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp41a49eb238k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp41a49eb238k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz ut ezr erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.q.ha h.cz ut erz t0 y0 d1x0 d1x2 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ue erz t0 y0 d1x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz re ut ez erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp41a49eb238k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp41a49eb238k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp41a49eb238k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp41a49eb238k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp41a49eb238k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp41a49eb238k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz ut ezr erz t0 y0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp41a49eb238k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp41a49eb238k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp41a49eb238k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp41a49eb238k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz t0 y0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp41a49eb238k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp41a49eb238k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz ut ezr erz t0 y0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d2x0
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with d1x0|d1x0
    ·exact False.elim (FQ.f6 lp41a49eb238k3 0 h.q.hv.1 ez kwz tf d1x0)
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp41a49eb238k6 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos ut ez kz kwz y0 d0x0 d2x0
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp41a49eb238k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 lp41a49eb238k6 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos h.pay.pole.1 tf y0 d3x0 d4x0 d4x3 d4x5 ve
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp41a49eb238k6 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d3x0 d3x1 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 lp41a49eb238k6 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos h.pay.pole.1 kz tf y0 d3x1 d4x0 d4x5 ve
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp41a49eb238k0 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp41a49eb238k3 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp41a49eb238k1 0 d0x0 d2x0 d4x0)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp41a49eb238k6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.cz h.pay.pos kwz y0 d0x1 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp41a49eb238k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos y0 d0x1 d2x0 d3x0 d4x0 d5x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp41a49eb238k3 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases step53 T (15) with d4x0|d4x0
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases step53 T (10) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz uk tf y0 d0x1 d1x1 d2x0 d2x2 d5x0 d6x0
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·exact False.elim (FQ.f2 lp41a49eb238k1 1 um d6x0 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp41a49eb238k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos uk tf y0 d0x1 d2x0 d5x0 d7x0
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz um kwz y0 d0x1 d1x1 d2x2 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz um kwz y0 d0x1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0
         ·exact False.elim (FQ.f2 lp41a49eb238k1 2 d2x0 d4x0 d6x0)
       ·rcases splitGap53 h.modT (by decide) (3) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lp41a49eb238k1 3 um d4x0 d5x0)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp41a49eb238k6 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos um uk kwz y0 d0x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp41a49eb238k6 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos um uk y0 d0x1 d3x0 d5x0 d6x0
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv av cm hg z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k10 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 z0x1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k10 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp41a49eb238k0 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k10 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k10 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k10 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp41a49eb238k13 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp41a49eb238k13 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp41a49eb238k13 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k10 5 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 re uk ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k10 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax1 wax2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k10 7 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d2x1
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 lp41a49eb238k1 4 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k10 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp41a49eb238k13 3 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp41a49eb238k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 9 ζ h.q.hi h.cz h.pay.pos h.pay.pole.1 re uk ue hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 10 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs xmu y d1x0 d1x1 d2x0 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 11 ζ h.q.he.2 h.q.hi h.cz h.pay.pos uk ur hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0 d5x1
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp41a49eb238k1 4 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 12 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 13 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue cm hk rv xmu y d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f8 lp41a49eb238k4 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp41a49eb238k4 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·exact False.elim (FQ.f9 lp41a49eb238k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (FQ.f9 lp41a49eb238k5 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp41a49eb238k10 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lp41a49eb238k3 1 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 1 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp41a49eb238k0 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases step53 p (1653) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 4 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (426) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 5 ζ h.q.hc h.q.hX h.q.ha h.cz ut lm high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact False.elim (FQ.f6 lp41a49eb238k3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 9 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor av lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp41a49eb238k12 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x370

section ProofsLocalPay71PriceProofF12863x181
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpf45d1ebdeer0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpf45d1ebdeer1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpf45d1ebdeer2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lpf45d1ebdeer3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lpf45d1ebdeer4:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpf45d1ebdeer5:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpf45d1ebdeer6:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpf45d1ebdeer7:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpf45d1ebdeer8:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpf45d1ebdeer9:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpf45d1ebdeer10:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lpf45d1ebdeer11:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpf45d1ebdeer12:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def lpf45d1ebdeer13:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpf45d1ebdeer14:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lpf45d1ebdeer15:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lpf45d1ebdeer16:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpf45d1ebdeer17:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpf45d1ebdeer18:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpf45d1ebdeer19:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpf45d1ebdeer20:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpf45d1ebdeer21:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpf45d1ebdeer22:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpf45d1ebdeer23:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpf45d1ebdeer24:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lpf45d1ebdeer25:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lpf45d1ebdeer26:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lpf45d1ebdeer27:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lpf45d1ebdeer28:FQ.R:=.le (.v 4) (.k 170)
private noncomputable def lpf45d1ebdeer29:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lpf45d1ebdeer30:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lpf45d1ebdeer31:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lpf45d1ebdeer32:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpf45d1ebdeer33:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpf45d1ebdeer34:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpf45d1ebdeer35:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpf45d1ebdeer36:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpf45d1ebdeer37:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpf45d1ebdeer38:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpf45d1ebdeer39:FQ.R:=.le (.k 256) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpf45d1ebdeer40:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpf45d1ebdeer41:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpf45d1ebdeer42:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lpf45d1ebdeer43:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpf45d1ebdeer44:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpf45d1ebdeer45:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lpf45d1ebdeer46:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lpf45d1ebdeer47:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lpf45d1ebdeer48:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lpf45d1ebdeer49:FQ.R:=.eq (.v 1) (.k 256)
private noncomputable def lpf45d1ebdeer50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def lpf45d1ebdeer51:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def lpf45d1ebdeer52:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpf45d1ebdeer53:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpf45d1ebdeer54:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def lpf45d1ebdeer55:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpf45d1ebdeer56:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpf45d1ebdeer57:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lpf45d1ebdeer58:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpf45d1ebdeer59:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 256))
private noncomputable def lpf45d1ebdeer60:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 114))
private noncomputable def lpf45d1ebdeer61:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpf45d1ebdeer62:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lpf45d1ebdeer63:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lpf45d1ebdeer64:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 256))
private noncomputable def lpf45d1ebdeer65:FQ.R:=.le (.v 8) (.k 230)
private noncomputable def lpf45d1ebdeer66:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lpf45d1ebdeer67:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lpf45d1ebdeer68:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def lpf45d1ebdeer69:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lpf45d1ebdeer70:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lpf45d1ebdeer71:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (3) (.k 256))
private noncomputable def lpf45d1ebdeer72:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lpf45d1ebdeer73:FQ.R:=.le (.v 3) (.k 141)
private noncomputable def lpf45d1ebdeer74:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpf45d1ebdeer75:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lpf45d1ebdeer76:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lpf45d1ebdeer77:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def lpf45d1ebdeer78:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lpf45d1ebdeer79:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lpf45d1ebdeer80:FQ.R:=.le (.v 8) (.k 798)
private noncomputable def lpf45d1ebdeer81:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (18391577157) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (1577786022) (.v 3))) (.mul (21806890262) (.sub (.v 4) (.v 5)))) (.mul (-6615339716) (.v 6))) (.mul (1577778022) (.sub (.v 7) (.v 5)))) (.mul (7130016196) (.v 8))) (.mul (884600347) (.v 9))) (.mul (1828299164) (.v 10))) (.mul (100) (.v 11))) (.mul (1068573086) (.v 12))) (.mul (396112011) (.v 13))) (.k 0)
private noncomputable def lpf45d1ebdeer82:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpf45d1ebdeer83:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpf45d1ebdeer84:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpf45d1ebdeer85:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpf45d1ebdeer86:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpf45d1ebdeer87:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpf45d1ebdeer88:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpf45d1ebdeer89:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpf45d1ebdeer90:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpf45d1ebdeer91:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpf45d1ebdeer92:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpf45d1ebdeer93:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lpf45d1ebdeer94:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpf45d1ebdeer95:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpf45d1ebdeer96:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpf45d1ebdeer97:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpf45d1ebdeer98:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lpf45d1ebdeer99:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lpf45d1ebdeer100:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpf45d1ebdeer101:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpf45d1ebdeer102:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpf45d1ebdeer103:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpf45d1ebdeer104:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpf45d1ebdeer105:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpf45d1ebdeer106:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpf45d1ebdeer107:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lpf45d1ebdeer108:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpf45d1ebdeer109:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpf45d1ebdeer110:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def lpf45d1ebdeer111:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 14)
private noncomputable def lpf45d1ebdeer112:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpf45d1ebdeer113:FQ.R:=.le (.k 256) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf45d1ebdeer114:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lpf45d1ebdeer115:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpf45d1ebdeer116:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpf45d1ebdeer117:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpf45d1ebdeer118:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpf45d1ebdeer119:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lpf45d1ebdeer120:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lpf45d1ebdeer121:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpf45d1ebdeer122:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def lpf45d1ebdeer123:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpf45d1ebdeer124:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpf45d1ebdeer125:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpf45d1ebdeer126:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpf45d1ebdeer127:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpf45d1ebdeer128:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpf45d1ebdeer129:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpf45d1ebdeer130:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpf45d1ebdeer131:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpf45d1ebdeer132:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpf45d1ebdeer133:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpf45d1ebdeer134:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpf45d1ebdeer135:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpf45d1ebdeer136:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpf45d1ebdeer137:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpf45d1ebdeer138:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpf45d1ebdeer139:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lpf45d1ebdeer140:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (18391577157) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (1577786022) (.v 3))) (.mul (21806890262) (.sub (.v 4) (.v 5)))) (.mul (-6615339716) (.v 6))) (.mul (1577778022) (.sub (.v 7) (.v 5)))) (.mul (7130016196) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (884600347) (.v 9))) (.mul (1828299164) (.v 10))) (.mul (-16157646671) (.v 11))) (.mul (100) (.v 12))) (.mul (1068573086) (.v 13))) (.mul (396112011) (.v 14))) (.k 0)
private noncomputable def lpf45d1ebdeer141:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lpf45d1ebdeer142:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpf45d1ebdeer143:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lpf45d1ebdeer144:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lpf45d1ebdeer145:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpf45d1ebdeer146:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 14)
private noncomputable def lpf45d1ebdeer147:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lpf45d1ebdeer148:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpf45d1ebdeer149:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpf45d1ebdeer150:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf45d1ebdeer151:FQ.R:=.le (.mul (-15) (.k 256)) (.v 14)
private noncomputable def lpf45d1ebdeer152:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpf45d1ebdeer153:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpf45d1ebdeer154:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpf45d1ebdeer155:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpf45d1ebdeer156:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lpf45d1ebdeer157:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lpf45d1ebdeer158:FQ.R:=.le (.mul (30) (.k 256)) (.v 14)
private noncomputable def lpf45d1ebdeer159:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lpf45d1ebdeer160:FQ.R:=.le (.mul (-13) (.k 256)) (.v 14)
private noncomputable def lpf45d1ebdeer161:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def lpf45d1ebdeer162:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 115))
private noncomputable def lpf45d1ebdeer163:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf45d1ebdeer164:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lpf45d1ebdeer165:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def lpf45d1ebdeer166:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf45d1ebdeer167:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpf45d1ebdeer168:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpf45d1ebdeer169:FQ.R:=.le (.add (.v 15) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lpf45d1ebdeer170:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpf45d1ebdeer171:FQ.R:=.le (.v 15) (.k 256)
private noncomputable def lpf45d1ebdeer172:FQ.R:=.le (.mul (-10) (.k 256)) (.v 14)
private noncomputable def lpf45d1ebdeer173:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lpf45d1ebdeer174:FQ.R:=.le (.v 15) (.mul (2) (.k 256))
private noncomputable def lpf45d1ebdeer175:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lpf45d1ebdeer176:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lpf45d1ebdeer177:FQ.R:=.le (.v 15) (.mul (3) (.k 256))
private noncomputable def lpf45d1ebdeer178:FQ.R:=.le (.mul (6) (.k 256)) (.v 14)
private noncomputable def lpf45d1ebdeer179:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def lpf45d1ebdeer180:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 3)
private noncomputable def lpf45d1ebdeer181:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpf45d1ebdeer182:FQ.R:=.le (.sub (.v 15) (.k 256)) (.v 13)
private noncomputable def lpf45d1ebdeer183:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lpf45d1ebdeer184:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (5) (.v 15))) (.v 14)
private noncomputable def lpf45d1ebdeer185:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lpf45d1ebdeer186:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpf45d1ebdeer187:FQ.R:=.le (.mul (4) (.v 11)) (.v 15)
private noncomputable def lpf45d1ebdeer188:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpf45d1ebdeer189:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lpf45d1ebdeer190:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpf45d1ebdeer191:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpf45d1ebdeer192:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lpf45d1ebdeer193:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lpf45d1ebdeer194:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpf45d1ebdeer195:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lpf45d1ebdeer196:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lpf45d1ebdeer197:FQ.R:=.le (.mul (0) (.k 256)) (.v 14)
private noncomputable def lpf45d1ebdeer198:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpf45d1ebdeer199:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpf45d1ebdeer200:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpf45d1ebdeer201:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lpf45d1ebdeer202:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 3)
private noncomputable def lpf45d1ebdeer203:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpf45d1ebdeer204:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lpf45d1ebdeer205:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 89))
private noncomputable def lpf45d1ebdeer206:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lpf45d1ebdeer207:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpf45d1ebdeer208:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpf45d1ebdeer209:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def lpf45d1ebdeer210:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lpf45d1ebdeer211:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def lpf45d1ebdeer212:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lpf45d1ebdeer213:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lpf45d1ebdeer214:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def lpf45d1ebdeer215:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lpf45d1ebdeer216:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lpf45d1ebdeer217:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lpf45d1ebdeer218:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf45d1ebdeer219:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpf45d1ebdeer220:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpf45d1ebdeer221:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lpf45d1ebdeer222:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpf45d1ebdeer223:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf45d1ebdeer224:FQ.R:=.le (.mul (-9) (.k 256)) (.v 14)
private noncomputable def lpf45d1ebdeer225:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf45d1ebdeer226:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lpf45d1ebdeer227:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def lpf45d1ebdeer228:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lpf45d1ebdeer229:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lpf45d1ebdeer230:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lpf45d1ebdeer231:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lpf45d1ebdeer232:FQ.R:=.le (.v 16) (.mul (3) (.k 256))
private noncomputable def lpf45d1ebdeer233:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpf45d1ebdeer234:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lpf45d1ebdeer235:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lpf45d1ebdeer236:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (5) (.v 16))) (.v 14)
@[reducible] private noncomputable def lpf45d1ebdeec0:List FQ.C:=[⟨[lpf45d1ebdeer0,lpf45d1ebdeer1],[1,1]⟩,⟨[lpf45d1ebdeer1,lpf45d1ebdeer0],[1,1]⟩,⟨[lpf45d1ebdeer2,lpf45d1ebdeer3],[1,1]⟩]
private theorem lpf45d1ebdeek0:FQ.allOk 1 lpf45d1ebdeec0=true:=by decide +kernel
@[reducible] private noncomputable def lpf45d1ebdeec1:List FQ.C:=[⟨[lpf45d1ebdeer4,lpf45d1ebdeer5],[1,1]⟩,⟨[lpf45d1ebdeer6,lpf45d1ebdeer7,lpf45d1ebdeer8,lpf45d1ebdeer9],[3,1,1,2]⟩]
private theorem lpf45d1ebdeek1:FQ.allOk 3 lpf45d1ebdeec1=true:=by decide +kernel
@[reducible] private noncomputable def lpf45d1ebdeec2:List FQ.C:=[⟨[lpf45d1ebdeer6,lpf45d1ebdeer10,lpf45d1ebdeer11,lpf45d1ebdeer12,lpf45d1ebdeer13,lpf45d1ebdeer14,lpf45d1ebdeer15],[10,12,-6,1,-6,2,10]⟩,⟨[lpf45d1ebdeer6,lpf45d1ebdeer16,lpf45d1ebdeer17,lpf45d1ebdeer18,lpf45d1ebdeer19,lpf45d1ebdeer20],[2,1,1,1,-3,1]⟩]
private theorem lpf45d1ebdeek2:FQ.allOk 6 lpf45d1ebdeec2=true:=by decide +kernel
@[reducible] private noncomputable def lpf45d1ebdeec3:List FQ.C:=[⟨[lpf45d1ebdeer21,lpf45d1ebdeer22,lpf45d1ebdeer23,lpf45d1ebdeer24,lpf45d1ebdeer25,lpf45d1ebdeer26,lpf45d1ebdeer27,lpf45d1ebdeer28],[3,3,5,6,1,-1,1,9]⟩,⟨[lpf45d1ebdeer6,lpf45d1ebdeer29,lpf45d1ebdeer24,lpf45d1ebdeer30,lpf45d1ebdeer31,lpf45d1ebdeer32,lpf45d1ebdeer33,lpf45d1ebdeer20],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem lpf45d1ebdeek3:FQ.allOk 7 lpf45d1ebdeec3=true:=by decide +kernel
@[reducible] private noncomputable def lpf45d1ebdeec4:List FQ.C:=[⟨[lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer34,lpf45d1ebdeer35,lpf45d1ebdeer36,lpf45d1ebdeer37,lpf45d1ebdeer38,lpf45d1ebdeer39,lpf45d1ebdeer40],[1,51,43,2,2,1,4,1,1]⟩,⟨[lpf45d1ebdeer21,lpf45d1ebdeer22,lpf45d1ebdeer23,lpf45d1ebdeer35,lpf45d1ebdeer41,lpf45d1ebdeer42,lpf45d1ebdeer43,lpf45d1ebdeer44,lpf45d1ebdeer45],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpf45d1ebdeer21,lpf45d1ebdeer22,lpf45d1ebdeer23,lpf45d1ebdeer35,lpf45d1ebdeer41,lpf45d1ebdeer42,lpf45d1ebdeer43,lpf45d1ebdeer44,lpf45d1ebdeer46],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpf45d1ebdeer47,lpf45d1ebdeer48,lpf45d1ebdeer49,lpf45d1ebdeer50,lpf45d1ebdeer51,lpf45d1ebdeer52,lpf45d1ebdeer53,lpf45d1ebdeer54],[12,36,24,-9,4,4,28,36]⟩]
private theorem lpf45d1ebdeek4:FQ.allOk 8 lpf45d1ebdeec4=true:=by decide +kernel
@[reducible] private noncomputable def lpf45d1ebdeec5:List FQ.C:=[⟨[lpf45d1ebdeer6,lpf45d1ebdeer16,lpf45d1ebdeer34,lpf45d1ebdeer35,lpf45d1ebdeer55,lpf45d1ebdeer56,lpf45d1ebdeer57,lpf45d1ebdeer58,lpf45d1ebdeer59,lpf45d1ebdeer60],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer23,lpf45d1ebdeer61,lpf45d1ebdeer42,lpf45d1ebdeer62,lpf45d1ebdeer63,lpf45d1ebdeer64,lpf45d1ebdeer65,lpf45d1ebdeer66],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer67,lpf45d1ebdeer68,lpf45d1ebdeer69,lpf45d1ebdeer70,lpf45d1ebdeer71,lpf45d1ebdeer72,lpf45d1ebdeer73,lpf45d1ebdeer74],[56,8,8,8,24,-4,-1,4,20,24]⟩,⟨[lpf45d1ebdeer6,lpf45d1ebdeer16,lpf45d1ebdeer34,lpf45d1ebdeer75,lpf45d1ebdeer76,lpf45d1ebdeer77,lpf45d1ebdeer78,lpf45d1ebdeer79,lpf45d1ebdeer32,lpf45d1ebdeer80],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lpf45d1ebdeek5:FQ.allOk 9 lpf45d1ebdeec5=true:=by decide +kernel
@[reducible] private noncomputable def lpf45d1ebdeec6:List FQ.C:=[⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer85,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer89,lpf45d1ebdeer90,lpf45d1ebdeer91,lpf45d1ebdeer92],[3,21390048588,25153960352,50441365405,20420691286,34825285529,8000,300,2653801041,5484897492,19845954148,44999979500,4733342066,3205719258,1188336033]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer94,lpf45d1ebdeer95,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer96,lpf45d1ebdeer97,lpf45d1ebdeer98,lpf45d1ebdeer99,lpf45d1ebdeer100,lpf45d1ebdeer101],[2,14260032392,2137146172,3244481178,16000,23216851686,200,1769200694,3656598328,46769336568,9986198254,2188980889,792224022,46769336568,50013795746]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer98,lpf45d1ebdeer99,lpf45d1ebdeer100,lpf45d1ebdeer33,lpf45d1ebdeer102,lpf45d1ebdeer103,lpf45d1ebdeer104],[2,14260032392,2137146172,36783154314,23216851686,200,1769200694,3656598328,2188980889,792224022,70154012852,59999994000,23384676284,46769336568,13230679432]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer21,lpf45d1ebdeer23,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer86,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer98,lpf45d1ebdeer99,lpf45d1ebdeer106,lpf45d1ebdeer107,lpf45d1ebdeer108],[2,14260032392,2137146172,50013833746,38000,23216851686,200,1769200694,23384668284,13230679432,2188980889,792224022,16000,46769352568,19728069956]⟩]
private theorem lpf45d1ebdeek6:FQ.allOk 14 lpf45d1ebdeec6=true:=by decide +kernel
@[reducible] private noncomputable def lpf45d1ebdeec7:List FQ.C:=[⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer110,lpf45d1ebdeer88,lpf45d1ebdeer89,lpf45d1ebdeer111,lpf45d1ebdeer112,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer115],[2,14260032392,2137146172,16718189347,10953854486,11394668767,23216851686,200,855051112,11418298766,24523069757,5425799022,54258006220,4510474857,792224022,914149582]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer89,lpf45d1ebdeer116,lpf45d1ebdeer111,lpf45d1ebdeer112,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer117,lpf45d1ebdeer115],[6,42780097176,6411438516,41604056921,53382790146,30790227762,69650555058,600,56441761122,6866834805,26538010410,155907183855,16951629019,2376672066,855051112,2742448746]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer89,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer117,lpf45d1ebdeer108,lpf45d1ebdeer119],[6,42780097176,6411438516,126054096589,64132138299,69650555058,600,79614079230,47054154267,133800280830,23099850585,25206659789,2376672066,1769200694,36084359283,106152089640]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer109,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer89,lpf45d1ebdeer112,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer120,lpf45d1ebdeer121,lpf45d1ebdeer122],[2,14260032392,2137146172,21376095794,17324453958,23216851686,200,3656598328,13598210414,30183773491,52338407578,2504880283,792224022,368814621,884600347,9583632712]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer123],[2,14260032392,2137146172,84075374738,55368159370,26908086670,11385322688,23216851686,200,8846003470,23384668284,53076036820,2504880283,792224022,19728069956,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer87,lpf45d1ebdeer105,lpf45d1ebdeer89,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer124,lpf45d1ebdeer125],[4,28520064784,4274292344,68552580756,36124150400,33908763396,46433703372,400,35384029880,2481778888,4831417768,41937918800,5009760566,1584448044,884601147,884599547]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer105,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer120,lpf45d1ebdeer126],[2,14260032392,2137146172,57537364328,19984145490,26908086670,15808324423,23216851686,200,23384668284,26538026410,2504880283,792224022,19728069956,13269005205,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer127],[12,85560194352,12822877032,203688130448,13752831300,161448520020,174463977768,139301110116,1200,35384013880,140308009704,106152137640,15029281698,4753344132,118368419736,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer109,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer89,lpf45d1ebdeer112,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer128],[24,171120388704,25645754064,543999941152,300753023112,322897040040,278602220232,2400,35384013880,43879179936,136623872256,348927955536,283072303040,30058563396,9506688264,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer89,lpf45d1ebdeer112,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer129,lpf45d1ebdeer130,lpf45d1ebdeer122],[2,14260032392,2137146172,45009973988,30871016358,23216851686,200,3656598328,21891622772,34330479670,16951870420,2504880283,792224022,451552080,433048267,17877045070]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer89,lpf45d1ebdeer116,lpf45d1ebdeer112,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer123],[2,14260032392,2137146172,83299381723,23216851686,200,8846003470,11999345596,26908086670,11385322688,14006634447,39069402373,2504880283,792224022,8342747268,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer87,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer89,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer124,lpf45d1ebdeer125],[4,28520064784,4274292344,104676731156,33908763396,46433703372,400,35384029880,2481778888,4831417768,36124150400,41937918800,5009760566,1584448044,884601147,884599547]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer105,lpf45d1ebdeer89,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer129,lpf45d1ebdeer126],[4,28520064784,4274292344,64129571021,36124166400,69292801276,46433703372,400,40215471648,6553864920,35384045880,5009760566,1584448044,32902274992,884600347,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer89,lpf45d1ebdeer112,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer127],[12,85560194352,12822877032,358260234818,75188255778,139301110116,1200,35384013880,41032287714,161448520020,99275721990,106152137640,15029281698,4753344132,19092697746,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer89,lpf45d1ebdeer112,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer128],[24,171120388704,25645754064,716520469636,150376511556,278602220232,2400,35384013880,82064575428,322897040040,198551443980,283072303040,30058563396,9506688264,38185395492,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer97,lpf45d1ebdeer89,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer129,lpf45d1ebdeer131,lpf45d1ebdeer122],[4,28520064784,4274292344,64869687541,86984808216,46433703372,400,7313196656,25721194344,740120520,59629933740,5009760566,1584448044,884601147,884599547,35384029880]⟩]
private theorem lpf45d1ebdeek7:FQ.allOk 15 lpf45d1ebdeec7=true:=by decide +kernel
@[reducible] private noncomputable def lpf45d1ebdeec8:List FQ.C:=[⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer125],[2,14260032392,2137146172,30999353918,2292138550,26908086670,29077329628,23216851686,200,8846003470,23384668284,17692022940,2504880283,792224022,19728069956,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer89,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer129,lpf45d1ebdeer126],[4,28520064784,4274292344,100253737421,69292801276,46433703372,400,40215471648,36124166400,6553864920,35384045880,5009760566,1584448044,32902274992,884600347,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer127],[12,85560194352,12822877032,365136650468,13752831300,174463977768,139301110116,1200,35384013880,140308009704,161448520020,106152137640,15029281698,4753344132,118368419736,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer128],[24,171120388704,25645754064,478144288656,169041718120,322897040040,348927955536,278602220232,2400,35384013880,280616019408,283072303040,30058563396,9506688264,236736839472,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer89,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer129,lpf45d1ebdeer132],[4,28520064784,4274292344,100253737421,69292801276,46433703372,400,40215471648,36124166400,6553864920,35384045880,5009760566,1584448044,32902274992,884600347,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer97,lpf45d1ebdeer89,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer129,lpf45d1ebdeer133,lpf45d1ebdeer122],[24,171120388704,25645754064,415756111656,495370862886,278602220232,2400,43879179936,136635175124,22132714060,348933606970,30058563396,9506688264,5307606882,884599547,194612188340]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer125],[2,14260032392,2137146172,57907440588,2292138550,29077329628,23216851686,200,8846003470,23384668284,26908086670,17692022940,2504880283,792224022,19728069956,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer89,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer129,lpf45d1ebdeer134,lpf45d1ebdeer122],[56,399280906976,59840092816,888967942824,10361687280,1182403333144,650071847208,5600,102384753184,360096720816,834819072360,70136647924,22182272616,14153615152,884599547,459992436440]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer120,lpf45d1ebdeer135],[2,14260032392,2137146172,44638435383,19984145490,15808324423,23216851686,200,23384668284,26908086670,26538026410,2504880283,792224022,19728069956,13269005205,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer105,lpf45d1ebdeer89,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer136,lpf45d1ebdeer130,lpf45d1ebdeer122],[2,14260032392,2137146172,57427656188,54596167978,23216851686,200,12779340234,10605328050,25982912020,2504880283,792224022,9122741906,225776040,658824307,24650326270]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer123],[2,14260032392,2137146172,110983461408,55368159370,11385322688,23216851686,200,8846003470,23384668284,26908086670,53076036820,2504880283,792224022,19728069956,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer97,lpf45d1ebdeer89,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer125],[2,14260032392,2137146172,86984770216,60446797806,23216851686,200,8846003470,3656598328,11385322688,26908086670,29077329628,17692022940,2504880283,792224022,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer136,lpf45d1ebdeer126],[22,156860356312,23508607892,756402893313,140211569160,319850625908,255385368546,2200,257231351124,269450942960,265380280100,27553683113,8714464242,217008769516,2653801041,7076802776]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer109,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer89,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer127],[12,85560194352,12822877032,378152108216,362680786836,161448520020,139301110116,1200,35384013880,21939589968,68311936128,174463977768,106152137640,15029281698,4753344132,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer89,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer136,lpf45d1ebdeer131,lpf45d1ebdeer122],[8,57040129568,8548584688,150374162717,1480241040,191661639372,92867406744,800,14626393312,51442388688,119259867480,10019521132,3168896088,884601147,2653800241,97306094170]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer89,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer123],[2,14260032392,2137146172,122368784096,78138804746,23216851686,200,8846003470,11999345596,26908086670,11385322688,53076036820,2504880283,792224022,8342747268,884600347]⟩]
private theorem lpf45d1ebdeek8:FQ.allOk 15 lpf45d1ebdeec8=true:=by decide +kernel
@[reducible] private noncomputable def lpf45d1ebdeec9:List FQ.C:=[⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer105,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer136,lpf45d1ebdeer126],[22,156860356312,23508607892,486951950353,140211569160,269450942960,319850625908,255385368546,2200,257231351124,265380280100,27553683113,8714464242,217008769516,2653801041,7076802776]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer105,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer136,lpf45d1ebdeer132],[22,156860356312,23508607892,486951950353,140211569160,269450942960,319850625908,255385368546,2200,257231351124,265380280100,27553683113,8714464242,217008769516,2653801041,7076802776]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer89,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer136,lpf45d1ebdeer133,lpf45d1ebdeer122],[48,342240777408,51291508128,928782978712,61957451060,1070355829002,557204440464,4800,87758359872,255578327308,689021202470,60117126792,19013376528,5307606882,2653800241,530760560200]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer109,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer89,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer123],[2,14260032392,2137146172,95460697426,78138804746,26908086670,23216851686,200,8846003470,11999345596,11385322688,53076036820,2504880283,792224022,8342747268,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer89,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer136,lpf45d1ebdeer134,lpf45d1ebdeer122],[104,741521684384,111131600944,1994671118936,19243133520,2438525307016,1207276287672,10400,190143113056,668751052944,1550378277240,130253774716,41195649144,14153615152,2653800241,1238441221800]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer89,lpf45d1ebdeer112,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer137,lpf45d1ebdeer130,lpf45d1ebdeer122],[2,14260032392,2137146172,53288428788,35386537158,23216851686,200,3656598328,24901969972,35835653270,22972564820,2504880283,792224022,301034720,583565627,26908086670]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer105,lpf45d1ebdeer97,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer137,lpf45d1ebdeer126],[20,142600323920,21371461720,725033463135,199841454900,290773296280,232168516860,2000,233846682840,269080866700,265380264100,25048802830,7922240220,197280699560,2653801041,6192202429]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer89,lpf45d1ebdeer112,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer127],[12,85560194352,12822877032,196811714798,161448520020,75188255778,139301110116,1200,35384013880,41032287714,99275721990,106152137640,15029281698,4753344132,19092697746,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer89,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer137,lpf45d1ebdeer131,lpf45d1ebdeer122],[2,14260032392,2137146172,35750621623,370060260,52338415578,23216851686,200,3656598328,12860597172,29814966870,2504880283,792224022,294867049,589733298,26538026410]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer105,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer137,lpf45d1ebdeer126],[20,142600323920,21371461720,455952596435,199841454900,269080866700,290773296280,232168516860,2000,233846682840,265380264100,25048802830,7922240220,197280699560,2653801041,6192202429]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer105,lpf45d1ebdeer116,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer137,lpf45d1ebdeer132],[20,142600323920,21371461720,455952596435,199841454900,269080866700,290773296280,232168516860,2000,233846682840,265380264100,25048802830,7922240220,197280699560,2653801041,6192202429]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer89,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer137,lpf45d1ebdeer133,lpf45d1ebdeer122],[2,14260032392,2137146172,36733510453,2335837920,49389749088,23216851686,200,3656598328,10894819512,28832078040,2504880283,792224022,294867049,98288883,24572248750]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer109,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer118,lpf45d1ebdeer105,lpf45d1ebdeer89,lpf45d1ebdeer116,lpf45d1ebdeer112,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer108,lpf45d1ebdeer123],[2,14260032392,2137146172,56391295053,26908086670,23216851686,200,8846003470,11999345596,11385322688,14006634447,39069402373,2504880283,792224022,8342747268,884600347]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer83,lpf45d1ebdeer109,lpf45d1ebdeer55,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer89,lpf45d1ebdeer113,lpf45d1ebdeer114,lpf45d1ebdeer137,lpf45d1ebdeer134,lpf45d1ebdeer122],[40,285200647840,42742923440,720909765440,7401205200,1046768311560,464337033720,4000,73131966560,257211943440,596299337400,50097605660,15844480440,7076807576,884599947,530760528200]⟩,⟨[lpf45d1ebdeer81,lpf45d1ebdeer82,lpf45d1ebdeer93,lpf45d1ebdeer94,lpf45d1ebdeer16,lpf45d1ebdeer85,lpf45d1ebdeer86,lpf45d1ebdeer138,lpf45d1ebdeer139,lpf45d1ebdeer90,lpf45d1ebdeer98,lpf45d1ebdeer99,lpf45d1ebdeer106,lpf45d1ebdeer107,lpf45d1ebdeer101,lpf45d1ebdeer115],[2,14260032392,2137146172,8659931522,23216851686,200,855051112,23915597018,4570747910,80662334250,2188980889,792224022,54848990920,2673001598,52756244492,914149582]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer141,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer105,lpf45d1ebdeer142,lpf45d1ebdeer143,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer98,lpf45d1ebdeer146,lpf45d1ebdeer108,lpf45d1ebdeer147],[6,6411438516,110349380942,69650571058,16000,600,5307602082,50308041704,39691926296,42780097176,226450268558,140307991704,41643949093,2376672066,39338246720,140308025704]⟩]
private theorem lpf45d1ebdeek9:FQ.allOk 15 lpf45d1ebdeec9=true:=by decide +kernel
@[reducible] private noncomputable def lpf45d1ebdeec10:List FQ.C:=[⟨[lpf45d1ebdeer140,lpf45d1ebdeer141,lpf45d1ebdeer83,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer138,lpf45d1ebdeer143,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer98,lpf45d1ebdeer146,lpf45d1ebdeer148,lpf45d1ebdeer101,lpf45d1ebdeer147],[6,6411438516,110349380942,69650571058,16000,600,5307602082,140308009704,42780097176,226450268558,29958610762,41643949093,2376672066,10969794984,150041307238,140308025704]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer141,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer138,lpf45d1ebdeer105,lpf45d1ebdeer142,lpf45d1ebdeer143,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer149,lpf45d1ebdeer150,lpf45d1ebdeer151],[6,6411438516,250657406646,69650571058,16000,600,5307602082,78676493440,10969794984,39691926296,42780097176,86142242854,140307991704,140308025704,2366671033,2376672066]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer152,lpf45d1ebdeer153,lpf45d1ebdeer145,lpf45d1ebdeer154,lpf45d1ebdeer155,lpf45d1ebdeer156,lpf45d1ebdeer157,lpf45d1ebdeer158],[3,21390048588,75020653619,34825277529,300,2653801041,5484897492,50308057704,50308049704,19845963148,89999959000,-4733358066,8000,48472940013,3205719258,1188336033]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer141,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer156,lpf45d1ebdeer159,lpf45d1ebdeer160,lpf45d1ebdeer161,lpf45d1ebdeer103,lpf45d1ebdeer101,lpf45d1ebdeer162],[6,42780097176,6411438516,110349414942,69650571058,16000,600,5307602082,10969794984,96945880026,-2366671033,2376672066,280616017408,140308009704,179999918000,140307991704]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer141,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer156,lpf45d1ebdeer159,lpf45d1ebdeer160,lpf45d1ebdeer103,lpf45d1ebdeer101,lpf45d1ebdeer163],[6,42780097176,6411438516,280616017408,110349414942,69650571058,16000,600,5307602082,10969794984,96945880026,-2366671033,2376672066,140308009704,179999918000,140308025704]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer141,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer145,lpf45d1ebdeer156,lpf45d1ebdeer164,lpf45d1ebdeer165,lpf45d1ebdeer166,lpf45d1ebdeer103],[6,42780097176,6411438516,100616099408,290349332942,69650571058,16000,600,5307602082,10969794984,179999918000,96945880026,-2366671033,2376672066,140308025704,140308009704]⟩]
private theorem lpf45d1ebdeek10:FQ.allOk 15 lpf45d1ebdeec10=true:=by decide +kernel
@[reducible] private noncomputable def lpf45d1ebdeec11:List FQ.C:=[⟨[lpf45d1ebdeer140,lpf45d1ebdeer141,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer167,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer105,lpf45d1ebdeer143,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer146,lpf45d1ebdeer108,lpf45d1ebdeer168,lpf45d1ebdeer169],[5,5342865430,42950231444,87021004353,57020127518,77048851721,19006722506,500,4423001735,58461670710,35650080980,112681720441,73973094976,1980560055,49320174890,21889808890,57020127518]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer141,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer167,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer105,lpf45d1ebdeer143,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer98,lpf45d1ebdeer146,lpf45d1ebdeer108,lpf45d1ebdeer169],[10,10685730860,120924157112,156530161594,140308025704,162853626998,46769368568,1000,8846003470,116923341420,71300161960,190339746658,112922495728,10944904445,3961120110,98640349780,140308025704]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer141,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer167,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer170,lpf45d1ebdeer143,lpf45d1ebdeer144,lpf45d1ebdeer146,lpf45d1ebdeer148,lpf45d1ebdeer101,lpf45d1ebdeer168,lpf45d1ebdeer169],[5,5342865430,116923326420,13047909377,18045680378,77048851721,19006722506,500,4423001735,38974447140,35650080980,112681720441,1980560055,9141495820,34998647836,21889808890,57020127518]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer141,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer167,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer170,lpf45d1ebdeer143,lpf45d1ebdeer144,lpf45d1ebdeer98,lpf45d1ebdeer146,lpf45d1ebdeer148,lpf45d1ebdeer101,lpf45d1ebdeer169],[10,10685730860,233846652840,43607665866,62359131424,162853626998,46769368568,1000,8846003470,77948894280,71300161960,190339746658,10944904445,3961120110,18282991640,34973601448,140308025704]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer138,lpf45d1ebdeer105,lpf45d1ebdeer142,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer154,lpf45d1ebdeer92,lpf45d1ebdeer171,lpf45d1ebdeer172,lpf45d1ebdeer173],[3,21390048588,55174690471,34825285529,8000,300,2653801041,39338246720,5484897492,19845963148,91835085691,70153995852,-4733342066,3205719258,35077006426,1188336033,35077006426]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer138,lpf45d1ebdeer105,lpf45d1ebdeer142,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer154,lpf45d1ebdeer174,lpf45d1ebdeer175,lpf45d1ebdeer176,lpf45d1ebdeer173],[3,21390048588,55174690471,34825285529,8000,300,2653801041,39338246720,5484897492,19845963148,91835085691,70153995852,-4733342066,35077006426,3205719258,1188336033,35077006426]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer23,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer138,lpf45d1ebdeer105,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer154,lpf45d1ebdeer155,lpf45d1ebdeer177,lpf45d1ebdeer175,lpf45d1ebdeer178,lpf45d1ebdeer173,lpf45d1ebdeer179],[8,57040129568,94209939528,92867406744,800,7076802776,157824559648,14626393312,318459815804,187077322272,-122971669118,36783148314,111930247293,8548584688,3168896088,111930247293,110349380942]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer105,lpf45d1ebdeer142,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer154,lpf45d1ebdeer177,lpf45d1ebdeer175,lpf45d1ebdeer178,lpf45d1ebdeer173,lpf45d1ebdeer108],[3,21390048588,55174690471,34825285529,8000,300,2653801041,25154020852,19845963148,91835085691,70153995852,-4733342066,35077006426,3205719258,1188336033,35077006426,19669123360]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer83,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer138,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer154,lpf45d1ebdeer177,lpf45d1ebdeer175,lpf45d1ebdeer178,lpf45d1ebdeer173,lpf45d1ebdeer180,lpf45d1ebdeer101,lpf45d1ebdeer181],[1,7130016196,18391574157,11608425843,100,884600347,19728069956,30611689897,4993091127,-1577778022,11692334142,1068573086,396112011,11692334142,8000,25006905873,1828299164]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer105,lpf45d1ebdeer142,lpf45d1ebdeer143,lpf45d1ebdeer145,lpf45d1ebdeer154,lpf45d1ebdeer182,lpf45d1ebdeer183,lpf45d1ebdeer184,lpf45d1ebdeer173,lpf45d1ebdeer185],[3,39338246720,15836443751,34825285529,8000,300,2653801041,5484897492,59184209868,21390048588,30815749132,-4733342066,3205719258,9506706267,1188336033,35077006426,25929607003]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer152,lpf45d1ebdeer153,lpf45d1ebdeer145,lpf45d1ebdeer154,lpf45d1ebdeer155,lpf45d1ebdeer183,lpf45d1ebdeer184,lpf45d1ebdeer186,lpf45d1ebdeer187,lpf45d1ebdeer188],[3,75020653619,34825277529,300,2653801041,5484897492,50308057704,50308049704,19845963148,89999959000,-4733358066,8000,9506706267,1188336033,3205719258,5941680165,-21390048588]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer152,lpf45d1ebdeer153,lpf45d1ebdeer145,lpf45d1ebdeer154,lpf45d1ebdeer155,lpf45d1ebdeer184,lpf45d1ebdeer186,lpf45d1ebdeer187,lpf45d1ebdeer189,lpf45d1ebdeer190],[3,75020653619,34825277529,300,2653801041,5484897492,50308057704,50308049704,19845963148,89999959000,-4733358066,8000,1188336033,3205719258,5941680165,-2376690071,7130016196]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer152,lpf45d1ebdeer143,lpf45d1ebdeer145,lpf45d1ebdeer154,lpf45d1ebdeer155,lpf45d1ebdeer191,lpf45d1ebdeer184,lpf45d1ebdeer173,lpf45d1ebdeer186,lpf45d1ebdeer192],[3,26541337044,51827003523,34825277529,300,2653801041,5484897492,35077002426,11883342321,43612658808,-4733358066,8000,23193650096,1188336033,5941680165,3205719258,9506706267]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer23,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer170,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer193,lpf45d1ebdeer194,lpf45d1ebdeer195,lpf45d1ebdeer196,lpf45d1ebdeer92,lpf45d1ebdeer197],[2,14260032392,135482732175,72787983555,6130524719,200,1769200694,3656598328,15589778856,42304871520,68489634143,21720303575,46242386451,-37310082431,13136521136,2137146172,792224022]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer141,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer87,lpf45d1ebdeer198,lpf45d1ebdeer145,lpf45d1ebdeer195,lpf45d1ebdeer156,lpf45d1ebdeer159,lpf45d1ebdeer160,lpf45d1ebdeer103,lpf45d1ebdeer33,lpf45d1ebdeer199,lpf45d1ebdeer163],[2,14260032392,2137146172,112629846510,23216851686,200,3656598328,1769200694,130691913710,21230424328,74776141998,-4327294399,792224022,46769336568,-70691919710,19461223634,82153382448]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer141,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer138,lpf45d1ebdeer142,lpf45d1ebdeer144,lpf45d1ebdeer195,lpf45d1ebdeer159,lpf45d1ebdeer160,lpf45d1ebdeer148,lpf45d1ebdeer200,lpf45d1ebdeer73,lpf45d1ebdeer201],[8,57040129568,8548584688,141911612496,49044205752,800,7076802776,143254193280,43823152992,106860378656,-118060776012,14098586521,3168896088,14626393312,118060776012,29071777244,187077322272]⟩]
private theorem lpf45d1ebdeek11:FQ.allOk 16 lpf45d1ebdeec11=true:=by decide +kernel
@[reducible] private noncomputable def lpf45d1ebdeec12:List FQ.C:=[⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer141,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer138,lpf45d1ebdeer195,lpf45d1ebdeer156,lpf45d1ebdeer159,lpf45d1ebdeer160,lpf45d1ebdeer200,lpf45d1ebdeer202,lpf45d1ebdeer101,lpf45d1ebdeer203],[2,14260032392,2137146172,51340078478,80662334250,23216851686,200,855051112,37627840748,-14243172464,3828948414,7342652015,792224022,18813920374,69092163384,59999994000,914149582]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer88,lpf45d1ebdeer170,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer193,lpf45d1ebdeer195,lpf45d1ebdeer204,lpf45d1ebdeer92,lpf45d1ebdeer176],[10,71300161960,261232182816,16222135890,209622995566,1000,8846003470,18282991640,46769288568,93538657136,119039584698,19383838592,46769368568,-140308025704,19440219229,10685730860,3961120110]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer141,lpf45d1ebdeer23,lpf45d1ebdeer167,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer170,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer193,lpf45d1ebdeer195,lpf45d1ebdeer164,lpf45d1ebdeer165,lpf45d1ebdeer205],[16,114080259136,17097169376,393027871936,135925348052,446378520388,1600,14153605552,29252786624,124718230848,523408517964,227022179288,130321853450,-390965432350,58849782637,6337792176,277454318706]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer141,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer138,lpf45d1ebdeer142,lpf45d1ebdeer144,lpf45d1ebdeer195,lpf45d1ebdeer164,lpf45d1ebdeer165,lpf45d1ebdeer148,lpf45d1ebdeer200],[10,71300161960,10685730860,233846652840,43607665866,162853626998,46769368568,1000,8846003470,120924187112,112922495728,119039584698,-140308025704,19440219229,3961120110,18282991640,140308025704]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer198,lpf45d1ebdeer170,lpf45d1ebdeer145,lpf45d1ebdeer206,lpf45d1ebdeer195,lpf45d1ebdeer207,lpf45d1ebdeer156,lpf45d1ebdeer208,lpf45d1ebdeer92,lpf45d1ebdeer209,lpf45d1ebdeer203],[6,42780097176,163767289096,41830002192,69650555058,600,2565153336,37627840748,54212007140,61393907466,162831278716,32497534076,177032807594,-34921473165,6411438516,2376672066,2742448746]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer105,lpf45d1ebdeer195,lpf45d1ebdeer156,lpf45d1ebdeer208,lpf45d1ebdeer92,lpf45d1ebdeer209,lpf45d1ebdeer108,lpf45d1ebdeer210,lpf45d1ebdeer211,lpf45d1ebdeer212,lpf45d1ebdeer101,lpf45d1ebdeer213,lpf45d1ebdeer214],[4,28520064784,46433703372,400,46769336568,36783154314,138196895312,-19969355179,4274292344,1584448044,39456139912,36783154314,167104969764,297426797214,83216833686,3538401388,73566276628]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer109,lpf45d1ebdeer167,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer105,lpf45d1ebdeer195,lpf45d1ebdeer156,lpf45d1ebdeer92,lpf45d1ebdeer209,lpf45d1ebdeer108,lpf45d1ebdeer215,lpf45d1ebdeer211,lpf45d1ebdeer212,lpf45d1ebdeer101,lpf45d1ebdeer216],[2,14260032392,370060260,12001559514,23216851686,200,23384668284,-3155556044,26004181254,2137146172,792224022,19728069956,884600347,46769330568,51843541168,59629933740,38539585924]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer105,lpf45d1ebdeer145,lpf45d1ebdeer195,lpf45d1ebdeer156,lpf45d1ebdeer208,lpf45d1ebdeer92,lpf45d1ebdeer209,lpf45d1ebdeer108,lpf45d1ebdeer217,lpf45d1ebdeer215,lpf45d1ebdeer218],[2,14260032392,15846666196,59629933740,23216851686,200,23384668284,59999994000,22115016675,76545326692,-9634896481,2137146172,792224022,19728069956,13269013205,884600347,42346342833]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer21,lpf45d1ebdeer167,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer105,lpf45d1ebdeer144,lpf45d1ebdeer195,lpf45d1ebdeer208,lpf45d1ebdeer92,lpf45d1ebdeer209,lpf45d1ebdeer108,lpf45d1ebdeer219,lpf45d1ebdeer220,lpf45d1ebdeer101,lpf45d1ebdeer216],[4,28520064784,92798540616,5692664344,46433703372,400,46769336568,4909389260,-34769987972,18807051613,4274292344,1584448044,39456139912,11385316688,1769200694,166769318568,152307378300]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer105,lpf45d1ebdeer145,lpf45d1ebdeer206,lpf45d1ebdeer195,lpf45d1ebdeer156,lpf45d1ebdeer208,lpf45d1ebdeer92,lpf45d1ebdeer209,lpf45d1ebdeer108,lpf45d1ebdeer221,lpf45d1ebdeer222],[6,42780097176,127812456236,287492339058,69650555058,600,70154004852,467492321058,155460713426,405688161804,286479349930,-55442699853,6411438516,2376672066,59184209868,87231988884,5307602082]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer141,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer198,lpf45d1ebdeer105,lpf45d1ebdeer170,lpf45d1ebdeer145,lpf45d1ebdeer206,lpf45d1ebdeer195,lpf45d1ebdeer207,lpf45d1ebdeer156,lpf45d1ebdeer223,lpf45d1ebdeer224],[6,42780097176,6411438516,9276009738,214604273190,69650555058,600,5307602082,10969794984,39456139912,152026012414,15686428366,12910747268,50780525716,60021661098,12981883197,2376672066]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer141,lpf45d1ebdeer83,lpf45d1ebdeer23,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer198,lpf45d1ebdeer105,lpf45d1ebdeer170,lpf45d1ebdeer145,lpf45d1ebdeer206,lpf45d1ebdeer195,lpf45d1ebdeer207,lpf45d1ebdeer156,lpf45d1ebdeer151,lpf45d1ebdeer225],[6,42780097176,6411438516,9276009738,214604273190,69650555058,600,5307602082,10969794984,39456139912,152026012414,15686428366,12910747268,50780525716,60021661098,2376672066,12981883197]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer141,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer23,lpf45d1ebdeer167,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer170,lpf45d1ebdeer193,lpf45d1ebdeer195,lpf45d1ebdeer207,lpf45d1ebdeer226,lpf45d1ebdeer188,lpf45d1ebdeer227],[3,3205719258,72520674885,26267796110,20612270332,788885011,39558635595,300,2653801041,5484897492,23384668284,2366679033,-26540232328,19440219229,-25997573231,-21390048588,1188336033]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer141,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer23,lpf45d1ebdeer167,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer170,lpf45d1ebdeer193,lpf45d1ebdeer195,lpf45d1ebdeer207,lpf45d1ebdeer189,lpf45d1ebdeer190,lpf45d1ebdeer227],[3,3205719258,72520674885,26267796110,20612270332,788885011,39558635595,300,2653801041,5484897492,23384668284,2366679033,-26540232328,19440219229,-18867557035,7130016196,1188336033]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer141,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer23,lpf45d1ebdeer167,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer170,lpf45d1ebdeer193,lpf45d1ebdeer195,lpf45d1ebdeer207,lpf45d1ebdeer228,lpf45d1ebdeer192,lpf45d1ebdeer227],[3,3205719258,72520674885,26267796110,20612270332,788885011,39558635595,300,2653801041,5484897492,23384668284,2366679033,-26540232328,19440219229,4607524643,21390048588,1188336033]⟩]
private theorem lpf45d1ebdeek12:FQ.allOk 16 lpf45d1ebdeec12=true:=by decide +kernel
@[reducible] private noncomputable def lpf45d1ebdeec13:List FQ.C:=[⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer167,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer170,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer154,lpf45d1ebdeer92,lpf45d1ebdeer229,lpf45d1ebdeer172,lpf45d1ebdeer230],[5,35650080980,99436525696,39290633657,31179565712,81426813499,23384684284,500,4423001735,9141495820,38974447140,59519792349,17486800724,38880438458,5342865430,17538503213,1980560055,17538503213]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer167,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer170,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer154,lpf45d1ebdeer231,lpf45d1ebdeer175,lpf45d1ebdeer176,lpf45d1ebdeer230],[5,35650080980,99436525696,39290633657,31179565712,81426813499,23384684284,500,4423001735,9141495820,38974447140,59519792349,17486800724,38880438458,17538503213,5342865430,1980560055,17538503213]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer167,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer170,lpf45d1ebdeer144,lpf45d1ebdeer145,lpf45d1ebdeer154,lpf45d1ebdeer232,lpf45d1ebdeer175,lpf45d1ebdeer178,lpf45d1ebdeer230],[5,35650080980,99436525696,39290633657,31179565712,81426813499,23384684284,500,4423001735,9141495820,38974447140,59519792349,17486800724,38880438458,17538503213,5342865430,1980560055,17538503213]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer82,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer16,lpf45d1ebdeer91,lpf45d1ebdeer138,lpf45d1ebdeer170,lpf45d1ebdeer154,lpf45d1ebdeer156,lpf45d1ebdeer232,lpf45d1ebdeer175,lpf45d1ebdeer178,lpf45d1ebdeer233,lpf45d1ebdeer180,lpf45d1ebdeer101,lpf45d1ebdeer203,lpf45d1ebdeer234],[1,7130016196,27807667019,55159732469,11608425843,100,4689864057,4423001735,16114228918,4772323983,2846330672,1068573086,396112011,2846330672,53076028820,25576995265,884600347,1710102224]⟩,⟨[lpf45d1ebdeer140,lpf45d1ebdeer83,lpf45d1ebdeer21,lpf45d1ebdeer167,lpf45d1ebdeer16,lpf45d1ebdeer84,lpf45d1ebdeer91,lpf45d1ebdeer86,lpf45d1ebdeer87,lpf45d1ebdeer170,lpf45d1ebdeer152,lpf45d1ebdeer143,lpf45d1ebdeer145,lpf45d1ebdeer155,lpf45d1ebdeer235,lpf45d1ebdeer183,lpf45d1ebdeer236,lpf45d1ebdeer230],[9,138631806112,100071460685,57957488288,111575869686,7100037099,900,7961403123,16454692476,51811304788,27514050096,64170145764,71830181444,29489584593,9617157774,138288911877,3565008099,27442198269]⟩]
private theorem lpf45d1ebdeek13:FQ.allOk 17 lpf45d1ebdeec13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x181:Rules53 .f 256 ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpf45d1ebdeek6 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ezr kwz l0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpf45d1ebdeek4 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpf45d1ebdeek0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor un ezr az hz.hw t0 y0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpf45d1ebdeek0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ezr erz az hz.hw t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr t0 y0 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.b0 h.cz h.pay.pole.1 un ezr hz.hw t0 y0 d1x2 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 ut ezr t0 y0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pole.1 un ezr hz.hw t0 y0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr hz.hw t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 10 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 ut ez ezr t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut ezr erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 10 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz ut ez ezr erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz ut ez ezr erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 10 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz ut ez ezr erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 10 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut ezr erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz t0 y0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr hz.hw t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 ut ez ezr t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 10 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.b0 h.cz h.limit ut ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpf45d1ebdeek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpf45d1ebdeek1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek7 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek8 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpf45d1ebdeek6 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 uk ez tf y0 d0x0 d1x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     exact Int.not_lt.mp fun ζ=>FQ.f14 lpf45d1ebdeek6 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 tf y0 d0x0 d1x0 d1x3 d1x5 ve
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpf45d1ebdeek6 3 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut ez tf y0 d0x0 d0x1 d1x0
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpf45d1ebdeek0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 14 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.pay.pos um av kwz tf y0 d0x0 d0x1 d1x1 d2x1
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut cm hg ie z0x1 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 15 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut cm hg ie z0x0 z0x1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek9 15 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpf45d1ebdeek0 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek10 0 ζ h.q.hL h.q.he.1 h.b0 h.so h.cz h.pay.pos um cm hg ie z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek10 0 ζ h.q.hL h.q.he.1 h.b0 h.so h.cz h.pay.pos um cm hg ie z0x0 z0x1 d0x0 d0x1 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek10 1 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie gr z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf45d1ebdeek13 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf45d1ebdeek13 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 5 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf45d1ebdeek13 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hk wax0 wax1 wax3 d0x0
    ·rcases step53 k (42) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 6 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.pos um ut hg ie hk hs wax0 wax1 wax3 d0x0 d1x0
     ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 7 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax3 d0x0 d2x0
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exact False.elim (FQ.f1 lpf45d1ebdeek0 0 d2x0 d3x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf45d1ebdeek13 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz um av hk g0x0 wax0 wax1 wax3 d0x0 d1x0 d2x1 d3x1 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 8 ζ h.q.hc h.q.he.1 h.b0 h.cz h.pay.pos um hg ie hk wax0 wax1 wax3 d0x0 d1x0 d2x1 d4x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek10 2 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ur ue ie hk hs g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf45d1ebdeek13 4 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hs lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 9 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpf45d1ebdeek0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 10 ζ h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ur ue ie hk hs g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 11 ζ h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ur ue ie hk hs y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 12 ζ h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ur cm ie hk hs rv y d0x0 d1x0 d2x1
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
   ·exact False.elim (FQ.f8 lpf45d1ebdeek4 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpf45d1ebdeek4 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 13 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·exact False.elim (FQ.f9 lpf45d1ebdeek5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (FQ.f9 lpf45d1ebdeek5 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek10 3 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek10 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d1x0 d2x0 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lpf45d1ebdeek2 0 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 14 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 d1x0 d2x0 d2x1 d3x0
     ·rcases step53 k (141) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lpf45d1ebdeek5 2 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x2 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek11 15 ζ h.q.hc h.q.hL h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d1x1 d1x2 d2x0 d3x0
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f1 lpf45d1ebdeek0 0 d1x1 d3x0)
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exact False.elim (FQ.f1 lpf45d1ebdeek0 0 d1x1 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos um high.eq g0x0 wax0 wax1 d1x2 d2x0 d3x1 d4x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg ie la high.eq wax0 wax2 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf45d1ebdeek10 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpf45d1ebdeek0 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 4 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·exact False.elim (FQ.f7 lpf45d1ebdeek3 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (798) with d4x0|d4x0
        ·exact False.elim (FQ.f9 lpf45d1ebdeek5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d4x0)
        ·rcases step53 k (213) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 5 ζ h.q.hc h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 6 ζ h.q.hc h.q.hv.2 h.q.ha h.b0 h.cz ut high.eq g0x0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0 d5x0
       ·exact False.elim (FQ.f7 lpf45d1ebdeek3 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 i (0) with d2x0|d2x0
      ·rcases step53 k (213) with d3x0|d3x0
       ·exact False.elim (FQ.f8 lpf45d1ebdeek4 3 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 8 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d3x0
      ·exact False.elim (FQ.f3 lpf45d1ebdeek1 1 h.q.he.2 d0x1 d1x0 d2x0)
     ·exact False.elim (FQ.f6 lpf45d1ebdeek2 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 12 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 13 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpf45d1ebdeek12 14 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x181
