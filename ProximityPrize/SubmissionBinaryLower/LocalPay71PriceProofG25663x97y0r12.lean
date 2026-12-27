import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp2d29aba1a3r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp2d29aba1a3r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp2d29aba1a3r2:FQ.R:=.le (.mul (2) (.k 512)) (.v 0)
private noncomputable def lp2d29aba1a3r3:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def lp2d29aba1a3r4:FQ.R:=.le (.k 512) (.v 0)
private noncomputable def lp2d29aba1a3r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp2d29aba1a3r6:FQ.R:=.le (.v 1) (.k 512)
private noncomputable def lp2d29aba1a3r7:FQ.R:=.le (.v 1) (.mul (2) (.k 512))
private noncomputable def lp2d29aba1a3r8:FQ.R:=.le (.v 1) (.mul (3) (.k 512))
private noncomputable def lp2d29aba1a3r9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp2d29aba1a3r10:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp2d29aba1a3r11:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp2d29aba1a3r12:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp2d29aba1a3r13:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp2d29aba1a3r14:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp2d29aba1a3r15:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 512)
private noncomputable def lp2d29aba1a3r16:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 512))
private noncomputable def lp2d29aba1a3r17:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp2d29aba1a3r18:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp2d29aba1a3r19:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp2d29aba1a3r20:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp2d29aba1a3r21:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def lp2d29aba1a3r22:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp2d29aba1a3r23:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 512))
private noncomputable def lp2d29aba1a3r24:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 230))
private noncomputable def lp2d29aba1a3r25:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp2d29aba1a3r26:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp2d29aba1a3r27:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 512))
private noncomputable def lp2d29aba1a3r28:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lp2d29aba1a3r29:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp2d29aba1a3r30:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp2d29aba1a3r31:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp2d29aba1a3r32:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp2d29aba1a3r33:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp2d29aba1a3r34:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp2d29aba1a3r35:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp2d29aba1a3r36:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp2d29aba1a3r37:FQ.R:=.eq (.v 5) (.mul (2) (.k 512))
private noncomputable def lp2d29aba1a3r38:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 340))
private noncomputable def lp2d29aba1a3r39:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp2d29aba1a3r40:FQ.R:=.eq (.v 4) (.mul (2) (.k 512))
private noncomputable def lp2d29aba1a3r41:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp2d29aba1a3r42:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp2d29aba1a3r43:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp2d29aba1a3r44:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp2d29aba1a3r45:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp2d29aba1a3r46:FQ.R:=.le (.neg (.v 1)) (.v 3)
private noncomputable def lp2d29aba1a3r47:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.k 34)) (.mul (31) (.v 1))) (.v 2)) (.v 5)) (.v 6)
private noncomputable def lp2d29aba1a3r48:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def lp2d29aba1a3r49:FQ.R:=.le (.v 6) (.k 20429)
private noncomputable def lp2d29aba1a3r50:FQ.R:=.le (.v 4) (.neg (.k 5126))
private noncomputable def lp2d29aba1a3r51:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp2d29aba1a3r52:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp2d29aba1a3r53:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp2d29aba1a3r54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 512)
private noncomputable def lp2d29aba1a3r55:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp2d29aba1a3r56:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 512))
private noncomputable def lp2d29aba1a3r57:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp2d29aba1a3r58:FQ.R:=.le (.mul (2) (.v 2)) (.v 3)
private noncomputable def lp2d29aba1a3r59:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.k 34)) (.mul (31) (.v 1)))) (.mul (40) (.v 6))) (.k 66)) (.mul (3) (.add (.add (.v 7) (.mul (8) (.v 3))) (.mul (4) (.v 2))))
private noncomputable def lp2d29aba1a3r60:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp2d29aba1a3r61:FQ.R:=.le (.v 5) (.neg (.k 5126))
private noncomputable def lp2d29aba1a3r62:FQ.R:=.le (.v 7) (.k 20433)
private noncomputable def lp2d29aba1a3r63:FQ.R:=.le (.mul (512) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 4) (.v 6)) (.v 5)))
private noncomputable def lp2d29aba1a3r64:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp2d29aba1a3r65:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def lp2d29aba1a3r66:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp2d29aba1a3r67:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp2d29aba1a3r68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 512))
private noncomputable def lp2d29aba1a3r69:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def lp2d29aba1a3r70:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp2d29aba1a3r71:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp2d29aba1a3r72:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def lp2d29aba1a3r73:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp2d29aba1a3r74:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 512))
private noncomputable def lp2d29aba1a3r75:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 229))
private noncomputable def lp2d29aba1a3r76:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 512))
private noncomputable def lp2d29aba1a3r77:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 178))
private noncomputable def lp2d29aba1a3r78:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp2d29aba1a3r79:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 512))
private noncomputable def lp2d29aba1a3r80:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lp2d29aba1a3r81:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp2d29aba1a3r82:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (15720087338) (.sub (.v 0) (.v 1))) (.mul (15720087338) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-1313537963) (.v 3))) (.mul (23995711741) (.sub (.v 4) (.v 5)))) (.mul (-22682173378) (.v 6))) (.mul (-1313538163) (.sub (.v 7) (.v 5)))) (.mul (693533151) (.v 8))) (.mul (1098117631) (.v 9))) (.mul (1634626723) (.v 10))) (.mul (10) (.v 11))) (.mul (1290930650) (.v 12))) (.mul (276697135) (.v 13))) (.mul (878825125) (.v 14))) (.k 0)
private noncomputable def lp2d29aba1a3r83:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp2d29aba1a3r84:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp2d29aba1a3r85:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp2d29aba1a3r86:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp2d29aba1a3r87:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp2d29aba1a3r88:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp2d29aba1a3r89:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp2d29aba1a3r90:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp2d29aba1a3r91:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp2d29aba1a3r92:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp2d29aba1a3r93:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp2d29aba1a3r94:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp2d29aba1a3r95:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp2d29aba1a3r96:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def lp2d29aba1a3r97:FQ.R:=.le (.mul (0) (.k 512)) (.v 14)
private noncomputable def lp2d29aba1a3r98:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def lp2d29aba1a3r99:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp2d29aba1a3r100:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp2d29aba1a3r101:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp2d29aba1a3r102:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp2d29aba1a3r103:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp2d29aba1a3r104:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lp2d29aba1a3r105:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lp2d29aba1a3r106:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def lp2d29aba1a3r107:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp2d29aba1a3r108:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 512))
private noncomputable def lp2d29aba1a3r109:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp2d29aba1a3r110:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp2d29aba1a3r111:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp2d29aba1a3r112:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp2d29aba1a3r113:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def lp2d29aba1a3r114:FQ.R:=.le (.mul (-4) (.k 512)) (.v 13)
private noncomputable def lp2d29aba1a3r115:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp2d29aba1a3r116:FQ.R:=.le (.mul (-3) (.k 512)) (.v 14)
private noncomputable def lp2d29aba1a3r117:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 258))
private noncomputable def lp2d29aba1a3r118:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp2d29aba1a3r119:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp2d29aba1a3r120:FQ.R:=.le (.mul (4) (.add (.k 258) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp2d29aba1a3r121:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp2d29aba1a3r122:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp2d29aba1a3r123:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp2d29aba1a3r124:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp2d29aba1a3r125:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp2d29aba1a3r126:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp2d29aba1a3r127:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp2d29aba1a3r128:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp2d29aba1a3r129:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp2d29aba1a3r130:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp2d29aba1a3r131:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp2d29aba1a3r132:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp2d29aba1a3r133:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp2d29aba1a3r134:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp2d29aba1a3r135:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp2d29aba1a3r136:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp2d29aba1a3r137:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp2d29aba1a3r138:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp2d29aba1a3r139:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp2d29aba1a3r140:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp2d29aba1a3r141:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp2d29aba1a3r142:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp2d29aba1a3r143:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp2d29aba1a3r144:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp2d29aba1a3r145:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp2d29aba1a3r146:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def lp2d29aba1a3r147:FQ.R:=.le (.mul (-8) (.k 512)) (.v 13)
private noncomputable def lp2d29aba1a3r148:FQ.R:=.le (.mul (-6) (.k 512)) (.v 14)
private noncomputable def lp2d29aba1a3r149:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2d29aba1a3r150:FQ.R:=.le (.mul (-12) (.k 512)) (.v 13)
private noncomputable def lp2d29aba1a3r151:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (15720087338) (.sub (.v 0) (.v 1))) (.mul (15720087338) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-1313537963) (.v 3))) (.mul (23995711741) (.sub (.v 4) (.v 5)))) (.mul (-22682173378) (.v 6))) (.mul (-1313538163) (.sub (.v 7) (.v 5)))) (.mul (693533151) (.v 8))) (.mul (120) (.v 6))) (.mul (1098117631) (.v 9))) (.mul (1634626723) (.v 10))) (.mul (-12926947363) (.v 11))) (.mul (10) (.v 12))) (.mul (1290930650) (.v 13))) (.mul (276697135) (.v 14))) (.mul (878825125) (.v 15))) (.k 0)
private noncomputable def lp2d29aba1a3r152:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def lp2d29aba1a3r153:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp2d29aba1a3r154:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp2d29aba1a3r155:FQ.R:=.le (.add (.mul (-12) (.k 512)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp2d29aba1a3r156:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp2d29aba1a3r157:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp2d29aba1a3r158:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def lp2d29aba1a3r159:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.neg (.k 49)))
private noncomputable def lp2d29aba1a3r160:FQ.R:=.le (.v 7) (.neg (.k 5126))
private noncomputable def lp2d29aba1a3r161:FQ.R:=.le (.mul (512) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2d29aba1a3r162:FQ.R:=.le (.add (.k 20429) (.k 1)) (.v 9)
private noncomputable def lp2d29aba1a3r163:FQ.R:=.le (.add (.neg (.k 5126)) (.k 1)) (.v 7)
private noncomputable def lp2d29aba1a3r164:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp2d29aba1a3r165:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def lp2d29aba1a3r166:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp2d29aba1a3r167:FQ.R:=.le (.mul (-12) (.k 512)) (.v 14)
private noncomputable def lp2d29aba1a3r168:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def lp2d29aba1a3r169:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def lp2d29aba1a3r170:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp2d29aba1a3r171:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def lp2d29aba1a3r172:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp2d29aba1a3r173:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def lp2d29aba1a3r174:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def lp2d29aba1a3r175:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp2d29aba1a3r176:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def lp2d29aba1a3r177:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2d29aba1a3r178:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 512))) (.v 14)
private noncomputable def lp2d29aba1a3r179:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp2d29aba1a3r180:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp2d29aba1a3r181:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp2d29aba1a3r182:FQ.R:=.le (.mul (4) (.k 512)) (.v 13)
private noncomputable def lp2d29aba1a3r183:FQ.R:=.le (.mul (9) (.k 512)) (.v 14)
private noncomputable def lp2d29aba1a3r184:FQ.R:=.le (.mul (6) (.k 512)) (.v 15)
private noncomputable def lp2d29aba1a3r185:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp2d29aba1a3r186:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp2d29aba1a3r187:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp2d29aba1a3r188:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def lp2d29aba1a3r189:FQ.R:=.le (.mul (-4) (.k 512)) (.v 15)
private noncomputable def lp2d29aba1a3r190:FQ.R:=.le (.mul (2) (.add (.k 230) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp2d29aba1a3r191:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def lp2d29aba1a3r192:FQ.R:=.le (.mul (0) (.k 512)) (.v 15)
private noncomputable def lp2d29aba1a3r193:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp2d29aba1a3r194:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp2d29aba1a3r195:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp2d29aba1a3r196:FQ.R:=.le (.v 9) (.k 20433)
private noncomputable def lp2d29aba1a3r197:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp2d29aba1a3r198:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def lp2d29aba1a3r199:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp2d29aba1a3r200:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp2d29aba1a3r201:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp2d29aba1a3r202:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp2d29aba1a3r203:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp2d29aba1a3r204:FQ.R:=.le (.mul (5) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2d29aba1a3r205:FQ.R:=.le (.mul (-4) (.k 512)) (.v 14)
private noncomputable def lp2d29aba1a3r206:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2d29aba1a3r207:FQ.R:=.le (.mul (-5) (.k 512)) (.v 14)
private noncomputable def lp2d29aba1a3r208:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp2d29aba1a3r209:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def lp2d29aba1a3r210:FQ.R:=.le (.mul (2) (.k 512)) (.v 13)
private noncomputable def lp2d29aba1a3r211:FQ.R:=.le (.mul (2) (.k 512)) (.v 14)
private noncomputable def lp2d29aba1a3r212:FQ.R:=.le (.v 16) (.mul (2) (.k 512))
private noncomputable def lp2d29aba1a3r213:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lp2d29aba1a3r214:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp2d29aba1a3r215:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp2d29aba1a3r216:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp2d29aba1a3r217:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp2d29aba1a3r218:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp2d29aba1a3r219:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp2d29aba1a3r220:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp2d29aba1a3r221:FQ.R:=.le (.mul (-9) (.k 512)) (.v 14)
private noncomputable def lp2d29aba1a3r222:FQ.R:=.le (.mul (2) (.add (.k 229) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp2d29aba1a3r223:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def lp2d29aba1a3r224:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def lp2d29aba1a3r225:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp2d29aba1a3r226:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp2d29aba1a3r227:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def lp2d29aba1a3r228:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def lp2d29aba1a3r229:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 174))
private noncomputable def lp2d29aba1a3r230:FQ.R:=.le (.mul (4) (.add (.k 174) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp2d29aba1a3r231:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp2d29aba1a3r232:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp2d29aba1a3r233:FQ.R:=.le (.v 9) (.k 1653)
private noncomputable def lp2d29aba1a3r234:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def lp2d29aba1a3r235:FQ.R:=.le (.v 3) (.k 426)
private noncomputable def lp2d29aba1a3r236:FQ.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def lp2d29aba1a3r237:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp2d29aba1a3r238:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp2d29aba1a3r239:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp2d29aba1a3r240:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp2d29aba1a3r241:FQ.R:=.le (.mul (-8) (.k 512)) (.v 14)
private noncomputable def lp2d29aba1a3r242:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp2d29aba1a3r243:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2d29aba1a3r244:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 512))
private noncomputable def lp2d29aba1a3r245:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 512))
private noncomputable def lp2d29aba1a3r246:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2d29aba1a3r247:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp2d29aba1a3r248:FQ.R:=.le (.add (.k 355) (.k 1)) (.v 10)
private noncomputable def lp2d29aba1a3r249:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp2d29aba1a3r250:FQ.R:=.le (.v 9) (.k 798)
private noncomputable def lp2d29aba1a3r251:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lp2d29aba1a3r252:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lp2d29aba1a3r253:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lp2d29aba1a3r254:FQ.R:=.le (.v 3) (.k 725)
private noncomputable def lp2d29aba1a3r255:FQ.R:=.le (.add (.k 725) (.k 1)) (.v 3)
private noncomputable def lp2d29aba1a3r256:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 512))
private noncomputable def lp2d29aba1a3r257:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 512))
private noncomputable def lp2d29aba1a3r258:FQ.R:=.le (.mul (17) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp2d29aba1a3r259:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp2d29aba1a3r260:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def lp2d29aba1a3r261:FQ.R:=.le (.v 17) (.mul (2) (.k 512))
private noncomputable def lp2d29aba1a3r262:FQ.R:=.le (.v 17) (.mul (3) (.k 512))
private noncomputable def lp2d29aba1a3r263:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp2d29aba1a3r264:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def lp2d29aba1a3r265:FQ.R:=.le (.sub (.v 16) (.v 17)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp2d29aba1a3r266:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def lp2d29aba1a3r267:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp2d29aba1a3r268:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def lp2d29aba1a3r269:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lp2d29aba1a3r270:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 17))) (.v 14)
private noncomputable def lp2d29aba1a3r271:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp2d29aba1a3r272:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp2d29aba1a3r273:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp2d29aba1a3r274:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def lp2d29aba1a3r275:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp2d29aba1a3r276:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def lp2d29aba1a3r277:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 18))) (.v 14)
private noncomputable def lp2d29aba1a3r278:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp2d29aba1a3r279:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp2d29aba1a3r280:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def lp2d29aba1a3r281:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lp2d29aba1a3r282:FQ.R:=.le (.mul (4) (.v 11)) (.v 18)
@[reducible] private noncomputable def lp2d29aba1a3c0:List FQ.C:=[⟨[lp2d29aba1a3r0,lp2d29aba1a3r1],[1,1]⟩,⟨[lp2d29aba1a3r1,lp2d29aba1a3r0],[1,1]⟩,⟨[lp2d29aba1a3r2,lp2d29aba1a3r3],[1,1]⟩]
private theorem lp2d29aba1a3k0:FQ.allOk 1 lp2d29aba1a3c0=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c1:List FQ.C:=[⟨[lp2d29aba1a3r4,lp2d29aba1a3r5,lp2d29aba1a3r6],[4,1,1]⟩,⟨[lp2d29aba1a3r4,lp2d29aba1a3r5,lp2d29aba1a3r7],[4,1,1]⟩,⟨[lp2d29aba1a3r4,lp2d29aba1a3r5,lp2d29aba1a3r8],[4,1,1]⟩,⟨[lp2d29aba1a3r9,lp2d29aba1a3r10,lp2d29aba1a3r11],[1,1,1]⟩]
private theorem lp2d29aba1a3k1:FQ.allOk 2 lp2d29aba1a3c1=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c2:List FQ.C:=[⟨[lp2d29aba1a3r12,lp2d29aba1a3r13],[1,1]⟩,⟨[lp2d29aba1a3r14,lp2d29aba1a3r15],[1,1]⟩,⟨[lp2d29aba1a3r16,lp2d29aba1a3r17],[1,1]⟩,⟨[lp2d29aba1a3r17,lp2d29aba1a3r16],[1,1]⟩,⟨[lp2d29aba1a3r9,lp2d29aba1a3r18,lp2d29aba1a3r19,lp2d29aba1a3r20],[3,1,1,2]⟩]
private theorem lp2d29aba1a3k2:FQ.allOk 3 lp2d29aba1a3c2=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c3:List FQ.C:=[⟨[lp2d29aba1a3r9,lp2d29aba1a3r21,lp2d29aba1a3r22,lp2d29aba1a3r23,lp2d29aba1a3r24,lp2d29aba1a3r25,lp2d29aba1a3r26],[10,12,-6,1,10,-6,2]⟩,⟨[lp2d29aba1a3r9,lp2d29aba1a3r21,lp2d29aba1a3r22,lp2d29aba1a3r27,lp2d29aba1a3r28,lp2d29aba1a3r25,lp2d29aba1a3r26],[10,12,-6,1,10,-6,2]⟩,⟨[lp2d29aba1a3r9,lp2d29aba1a3r29,lp2d29aba1a3r30,lp2d29aba1a3r31,lp2d29aba1a3r32,lp2d29aba1a3r33],[2,1,1,1,-3,1]⟩,⟨[lp2d29aba1a3r9,lp2d29aba1a3r29,lp2d29aba1a3r34,lp2d29aba1a3r35,lp2d29aba1a3r36,lp2d29aba1a3r37,lp2d29aba1a3r38],[5,3,3,3,1,-4,6]⟩,⟨[lp2d29aba1a3r9,lp2d29aba1a3r29,lp2d29aba1a3r34,lp2d29aba1a3r39,lp2d29aba1a3r40,lp2d29aba1a3r41,lp2d29aba1a3r42],[5,3,3,1,-4,3,6]⟩]
private theorem lp2d29aba1a3k3:FQ.allOk 6 lp2d29aba1a3c3=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c4:List FQ.C:=[⟨[lp2d29aba1a3r43,lp2d29aba1a3r44,lp2d29aba1a3r45,lp2d29aba1a3r46,lp2d29aba1a3r47,lp2d29aba1a3r48,lp2d29aba1a3r49,lp2d29aba1a3r50],[39,38,1,8,1,1,1,4]⟩]
private theorem lp2d29aba1a3k4:FQ.allOk 7 lp2d29aba1a3c4=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c5:List FQ.C:=[⟨[lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r34,lp2d29aba1a3r35,lp2d29aba1a3r51,lp2d29aba1a3r52,lp2d29aba1a3r53,lp2d29aba1a3r54,lp2d29aba1a3r55],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r34,lp2d29aba1a3r35,lp2d29aba1a3r51,lp2d29aba1a3r52,lp2d29aba1a3r53,lp2d29aba1a3r56,lp2d29aba1a3r55],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r34,lp2d29aba1a3r35,lp2d29aba1a3r51,lp2d29aba1a3r52,lp2d29aba1a3r53,lp2d29aba1a3r57,lp2d29aba1a3r55],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp2d29aba1a3r43,lp2d29aba1a3r44,lp2d29aba1a3r58,lp2d29aba1a3r59,lp2d29aba1a3r60,lp2d29aba1a3r61,lp2d29aba1a3r62,lp2d29aba1a3r63],[155,155,6,1,30,60,3,10]⟩,⟨[lp2d29aba1a3r43,lp2d29aba1a3r44,lp2d29aba1a3r45,lp2d29aba1a3r35,lp2d29aba1a3r64,lp2d29aba1a3r65,lp2d29aba1a3r66,lp2d29aba1a3r67,lp2d29aba1a3r68],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp2d29aba1a3r43,lp2d29aba1a3r44,lp2d29aba1a3r45,lp2d29aba1a3r35,lp2d29aba1a3r64,lp2d29aba1a3r65,lp2d29aba1a3r66,lp2d29aba1a3r67,lp2d29aba1a3r69],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp2d29aba1a3k5:FQ.allOk 8 lp2d29aba1a3c5=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c6:List FQ.C:=[⟨[lp2d29aba1a3r9,lp2d29aba1a3r29,lp2d29aba1a3r34,lp2d29aba1a3r35,lp2d29aba1a3r70,lp2d29aba1a3r71,lp2d29aba1a3r72,lp2d29aba1a3r73,lp2d29aba1a3r74,lp2d29aba1a3r75],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp2d29aba1a3r9,lp2d29aba1a3r29,lp2d29aba1a3r34,lp2d29aba1a3r35,lp2d29aba1a3r70,lp2d29aba1a3r71,lp2d29aba1a3r72,lp2d29aba1a3r73,lp2d29aba1a3r76,lp2d29aba1a3r77],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp2d29aba1a3r9,lp2d29aba1a3r29,lp2d29aba1a3r34,lp2d29aba1a3r35,lp2d29aba1a3r51,lp2d29aba1a3r65,lp2d29aba1a3r78,lp2d29aba1a3r79,lp2d29aba1a3r80,lp2d29aba1a3r81],[10,14,6,2,2,12,-6,1,10,6]⟩]
private theorem lp2d29aba1a3k6:FQ.allOk 9 lp2d29aba1a3c6=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c7:List FQ.C:=[⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r84,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r86,lp2d29aba1a3r87,lp2d29aba1a3r88,lp2d29aba1a3r89,lp2d29aba1a3r90,lp2d29aba1a3r91,lp2d29aba1a3r92,lp2d29aba1a3r93,lp2d29aba1a3r94,lp2d29aba1a3r95],[3,2080599453,800,24113735580,200,200,30,3294352893,54807755638,4903880169,23046525834,44999995100,3940614289,3872791950,830091405,2636475375]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r84,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r87,lp2d29aba1a3r88,lp2d29aba1a3r89,lp2d29aba1a3r90,lp2d29aba1a3r91,lp2d29aba1a3r92,lp2d29aba1a3r93,lp2d29aba1a3r94,lp2d29aba1a3r96,lp2d29aba1a3r97],[3,2080599453,800,24113735580,200,200,3294352893,54807755638,4903880169,23046525834,44999995100,3940614289,3872791950,830091405,30,2636475375]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r43,lp2d29aba1a3r86,lp2d29aba1a3r87,lp2d29aba1a3r99,lp2d29aba1a3r89,lp2d29aba1a3r100,lp2d29aba1a3r101,lp2d29aba1a3r102,lp2d29aba1a3r103,lp2d29aba1a3r104,lp2d29aba1a3r105,lp2d29aba1a3r106],[4,2774132604,5163722600,62880347752,40,4392470524,48380385240,6538506892,29271294488,800,90728693512,90728694312,20675346121,1106788540,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r43,lp2d29aba1a3r87,lp2d29aba1a3r99,lp2d29aba1a3r89,lp2d29aba1a3r100,lp2d29aba1a3r101,lp2d29aba1a3r102,lp2d29aba1a3r103,lp2d29aba1a3r104,lp2d29aba1a3r105,lp2d29aba1a3r96,lp2d29aba1a3r97],[4,2774132604,5163722600,62880347752,4392470524,48380385240,6538506892,29271294488,800,90728693512,90728694312,20675346121,1106788540,40,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r86,lp2d29aba1a3r87,lp2d29aba1a3r89,lp2d29aba1a3r100,lp2d29aba1a3r101,lp2d29aba1a3r102,lp2d29aba1a3r103,lp2d29aba1a3r105,lp2d29aba1a3r108,lp2d29aba1a3r109],[4,2774132604,5163722600,48380385240,14499962512,40,4392470524,6538506892,77651679728,800,42348308272,90728694312,1106788540,17160045621,3515300500]⟩]
private theorem lp2d29aba1a3k7:FQ.allOk 15 lp2d29aba1a3c7=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c8:List FQ.C:=[⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r110,lp2d29aba1a3r111,lp2d29aba1a3r91,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r115,lp2d29aba1a3r116,lp2d29aba1a3r117],[124,85998110724,160075400600,5626742095018,12518513437616,134609054058,1240,10170702264,640150122164,117379980958,7681801490768,-1239580567475,34310444740,125995883980,108974315500,301289822268]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r70,lp2d29aba1a3r119,lp2d29aba1a3r86,lp2d29aba1a3r110,lp2d29aba1a3r91,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r116,lp2d29aba1a3r120],[4,2774132604,5163722600,5199264364,189066870684,125995883980,34332971952,4392470524,40,4392470524,38825840264,52709647088,-7471403085,1106788540,3515300500,6538506892]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r119,lp2d29aba1a3r110,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r115,lp2d29aba1a3r96,lp2d29aba1a3r97],[4,2774132604,5163722600,163887682804,292048354233,9813571107,10930977416,2757843801,75322455567,37191213541,131171729792,-20548416869,1106788540,1634626723,40,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r86,lp2d29aba1a3r111,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r112,lp2d29aba1a3r121,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r122,lp2d29aba1a3r115,lp2d29aba1a3r116],[4,2774132604,5163722600,175539816445,308838297101,40,19225551062,97385205975,8352886948,147760877084,2736801558,-24225541937,1106788540,919281267,1634626723,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r111,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r112,lp2d29aba1a3r121,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r122,lp2d29aba1a3r115,lp2d29aba1a3r96,lp2d29aba1a3r97],[4,2774132604,5163722600,175539816445,308838297101,19225551062,97385205975,8352886948,147760877084,2736801558,-24225541937,1106788540,919281267,1634626723,40,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r122,lp2d29aba1a3r124,lp2d29aba1a3r125,lp2d29aba1a3r116],[12,8322397812,15491167800,167296158740,57519922656,140411967216,120,197661175980,136093041468,417519886656,-105871149811,3320365620,4392470524,116477520792,263548233840,10545901500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r122,lp2d29aba1a3r124,lp2d29aba1a3r125,lp2d29aba1a3r96,lp2d29aba1a3r97],[12,8322397812,15491167800,167296158740,57519922656,140411967216,197661175980,136093041468,417519886656,-105871149811,3320365620,4392470524,116477520792,263548233840,120,10545901500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r89,lp2d29aba1a3r91,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r126,lp2d29aba1a3r127,lp2d29aba1a3r116,lp2d29aba1a3r128],[4,2774132604,5163722600,2214829418,133258877818,40,21889879364,23474467792,58487878828,-20648814657,1106788540,15351372472,36643118846,2196235262,3515300500,95248590312]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r116,lp2d29aba1a3r129],[4,2774132604,5163722600,246105776420,194872130112,2879283832,40,21962352620,45364347156,95248590312,131774116520,-20648814657,1106788540,38825840264,3515300500,2196235262]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r130,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r116,lp2d29aba1a3r131],[4,2774132604,5163722600,82782653504,34428290228,40,21962352620,32988648312,95248590312,12375698844,43924706040,-20648814657,1106788540,26450141420,3515300500,2196235262]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r126,lp2d29aba1a3r116,lp2d29aba1a3r132],[4,2774132604,5163722600,180218718560,107022719632,13860460142,40,45364347156,95248590312,65887058660,-20648814657,1106788540,38825840264,32943528930,3515300500,2196235262]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r116,lp2d29aba1a3r133],[12,8322397812,15491167800,364957334720,189294043176,140411967216,120,43924705240,136093041468,285745770936,131774118120,-61946443971,3320365620,116477520792,10545901500,1098117631]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r116,lp2d29aba1a3r134],[24,16644795624,30982335600,817764079920,554286907312,280823934432,240,43924705240,272186082936,571491541872,351397646720,-123892887942,6640731240,232955041584,21091803000,1098117631]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r127,lp2d29aba1a3r96,lp2d29aba1a3r97],[4,2774132604,5163722600,147275189630,194872130112,2879283832,21962352620,45364347156,95248590312,131774116520,-20648814657,1106788540,38825840264,2196235262,40,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r136,lp2d29aba1a3r116,lp2d29aba1a3r137,lp2d29aba1a3r128],[8,5548265208,10327445200,28300601633,233574226506,80,13077013784,65706580732,14798358864,123581984678,-41297629314,2213577080,3294352913,7030601000,1098117611,109811763500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r130,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r136,lp2d29aba1a3r116,lp2d29aba1a3r132],[4,2774132604,5163722600,66310889039,45409466538,40,22007472002,73286237692,23356875154,43924706040,-20648814657,1106788540,15468965110,1098117631,3515300500,1098117631]⟩]
private theorem lp2d29aba1a3k8:FQ.allOk 16 lp2d29aba1a3c8=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c9:List FQ.C:=[⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r130,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r116,lp2d29aba1a3r133],[12,8322397812,15491167800,270310313132,103284870684,120,43924705240,98965944936,285745770936,37127096532,131774118120,-61946443971,3320365620,79350424260,10545901500,1098117631]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r130,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r116,lp2d29aba1a3r134],[24,16644795624,30982335600,540620626264,206569741368,240,43924705240,197931889872,571491541872,74254193064,351397646720,-123892887942,6640731240,158700848520,21091803000,1098117631]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r135,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r136,lp2d29aba1a3r116,lp2d29aba1a3r138,lp2d29aba1a3r128],[4,2774132604,5163722600,22386182899,111296525198,40,6493387910,45118982,29361531652,45319228174,-20648814657,1106788540,1098117651,3515300500,1098117611,43924705640]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r112,lp2d29aba1a3r130,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r116,lp2d29aba1a3r129],[4,2774132604,5163722600,148669711364,40,21962352620,42485063324,95248590312,2879283832,31458767632,100315348888,-20648814657,1106788540,35946556432,3515300500,2196235262]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r116,lp2d29aba1a3r139,lp2d29aba1a3r131],[4,2774132604,5163722600,71801476994,45409466738,40,43924705640,22007471802,73286237292,23356875354,-20648814657,1106788540,15468964910,3515300500,1098117651,1098117611]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r136,lp2d29aba1a3r116,lp2d29aba1a3r132],[4,2774132604,5163722600,86878719925,41135661772,68766341692,40,45364347156,73286237692,43924706040,-20648814657,1106788540,38825840264,1098117631,3515300500,1098117631]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r136,lp2d29aba1a3r116,lp2d29aba1a3r140],[4,2774132604,5163722600,86878719925,41135661772,68766341692,40,45364347156,73286237692,43924706040,-20648814657,1106788540,38825840264,1098117631,3515300500,1098117631]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r135,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r136,lp2d29aba1a3r116,lp2d29aba1a3r141,lp2d29aba1a3r128],[24,16644795624,30982335600,167260625724,634835622858,240,27979151350,11251890002,198131542132,260934192934,-123892887942,6640731240,6588705906,21091803000,1098117611,241585881620]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r135,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r136,lp2d29aba1a3r116,lp2d29aba1a3r142,lp2d29aba1a3r128],[56,38837856456,72292116400,302425384476,1514226648332,560,90907430740,631665748,411061443128,634469194436,-289083405198,15495039560,17569882336,49214207000,1098117611,571021174520]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r122,lp2d29aba1a3r124,lp2d29aba1a3r136,lp2d29aba1a3r96,lp2d29aba1a3r97],[36,24967193436,46473503400,174022711216,507515785632,329435294100,231010774548,725463192288,177268349856,-163876979693,9961096860,4392470444,172164212520,13177411692,360,31637704500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r126,lp2d29aba1a3r143,lp2d29aba1a3r116],[4,2774132604,5163722600,81388131770,107022719632,13860460142,40,45364347156,95248590312,65887058660,-20648814657,1106788540,38825840264,32943528930,2196235262,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r126,lp2d29aba1a3r143,lp2d29aba1a3r96,lp2d29aba1a3r97],[4,2774132604,5163722600,81388131770,107022719632,13860460142,45364347156,95248590312,65887058660,-20648814657,1106788540,38825840264,32943528930,2196235262,40,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r91,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r144,lp2d29aba1a3r116,lp2d29aba1a3r137,lp2d29aba1a3r128],[80,55482652080,103274452000,1013222555895,2848393150590,800,130770137840,223698390820,1019136138530,436895199640,-412976293140,22135770800,18321559423,70306010000,25603145817,1721756212010]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r116,lp2d29aba1a3r131],[4,2774132604,5163722600,114331660700,63098014392,46803989072,40,21962352620,45364347156,95248590312,43924706040,-20648814657,1106788540,38825840264,3515300500,2196235262]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r144,lp2d29aba1a3r116,lp2d29aba1a3r132],[44,30515458644,56800948600,1554140028070,979588742372,514843879792,440,499007818716,981847435572,658870587400,-227136961227,12174673940,427084242904,6588705786,38668305500,17569882096]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r135,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r144,lp2d29aba1a3r116,lp2d29aba1a3r138,lp2d29aba1a3r128],[8,5548265208,10327445200,72225307073,244555403416,80,12986775820,90237964,58723063304,90638456348,-41297629314,2213577080,1098117651,7030601000,3294352873,120792940810]⟩]
private theorem lp2d29aba1a3k9:FQ.allOk 16 lp2d29aba1a3c9=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c10:List FQ.C:=[⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r144,lp2d29aba1a3r116,lp2d29aba1a3r140],[44,30515458644,56800948600,1554140028070,979588742372,514843879792,440,499007818716,981847435572,658870587400,-227136961227,12174673940,427084242904,6588705786,38668305500,17569882096]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r135,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r144,lp2d29aba1a3r116,lp2d29aba1a3r141,lp2d29aba1a3r128],[48,33289591248,61964671200,532182428628,1368501834306,480,44977126190,33484956514,418225437284,510887209358,-247785775884,13281462480,6588705906,42183606000,3294352873,658870587400]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r135,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r144,lp2d29aba1a3r116,lp2d29aba1a3r142,lp2d29aba1a3r128],[104,72127447704,134256787600,988344285044,3113333186948,1040,168828085660,1173093532,763399822952,1178299932524,-536869181082,28776502040,17569882336,91397813000,3294352873,1537364701800]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r122,lp2d29aba1a3r124,lp2d29aba1a3r144,lp2d29aba1a3r96,lp2d29aba1a3r97],[60,41611989060,77455839000,516982164500,648198467340,856531762980,626603838600,1692277082520,53861368740,-243845162395,16601828100,13177411492,528526235220,13177411692,600,52729507500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r91,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r145,lp2d29aba1a3r116,lp2d29aba1a3r137,lp2d29aba1a3r128],[60,41611989060,77455839000,507995474855,2365314355730,600,98077603380,442597184460,901763799570,144455805500,-309732219855,16601828100,18321559423,52729507500,14621969507,1428728854680]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r145,lp2d29aba1a3r116,lp2d29aba1a3r132],[20,13870663020,25818613000,752847712615,535113598160,234019945360,200,226821735780,476242951560,329435293300,-103244073285,5533942700,194129201320,3294352893,17576502500,7686823417]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r135,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r145,lp2d29aba1a3r116,lp2d29aba1a3r138,lp2d29aba1a3r128],[4,2774132604,5163722600,31537163324,133258878218,40,6493387910,45118982,29361531652,45319228174,-20648814657,1106788540,732078434,3515300500,1464156828,65887058660]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r124,lp2d29aba1a3r145,lp2d29aba1a3r116,lp2d29aba1a3r140],[20,13870663020,25818613000,752847712615,535113598160,234019945360,200,226821735780,476242951560,329435293300,-103244073285,5533942700,194129201320,3294352893,17576502500,7686823417]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r135,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r145,lp2d29aba1a3r116,lp2d29aba1a3r141,lp2d29aba1a3r128],[4,2774132604,5163722600,38857947464,125938094078,40,4053126530,2485380362,34242054412,42878966794,-20648814657,1106788540,732078434,3515300500,244026138,61006535900]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r135,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r145,lp2d29aba1a3r116,lp2d29aba1a3r142,lp2d29aba1a3r128],[40,27741326040,51637226000,322692417380,1332588782180,400,64933879100,451189820,293615316520,453192281740,-206488146570,11067885400,8784941168,35153005000,1098117621,658870586600]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r113,lp2d29aba1a3r114,lp2d29aba1a3r122,lp2d29aba1a3r124,lp2d29aba1a3r145,lp2d29aba1a3r96,lp2d29aba1a3r97],[4,2774132604,5163722600,37027752129,45409466438,65887058660,43969824522,117210942732,1394522634,-16988422587,1106788540,732078414,37431317630,1098117641,40,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r110,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r121,lp2d29aba1a3r130,lp2d29aba1a3r146,lp2d29aba1a3r147,lp2d29aba1a3r115,lp2d29aba1a3r148],[4,2774132604,5163722600,29704894649,32715953012,31675525939,40,2757843801,42606502555,37191213541,10930977416,109309774960,-20548416869,1106788540,1634626723,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r86,lp2d29aba1a3r111,lp2d29aba1a3r91,lp2d29aba1a3r112,lp2d29aba1a3r121,lp2d29aba1a3r146,lp2d29aba1a3r147,lp2d29aba1a3r122,lp2d29aba1a3r115,lp2d29aba1a3r148],[4,2774132604,5163722600,78154610470,308838297101,97385205975,40,19225551062,8352886948,147760877084,2736801558,-24225541937,1106788540,919281267,1634626723,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r146,lp2d29aba1a3r147,lp2d29aba1a3r122,lp2d29aba1a3r124,lp2d29aba1a3r125,lp2d29aba1a3r148],[12,8322397812,15491167800,167296158740,57519922656,140411967216,120,197661175980,136093041468,417519886656,-105871149811,3320365620,4392470524,116477520792,263548233840,10545901500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r146,lp2d29aba1a3r147,lp2d29aba1a3r124,lp2d29aba1a3r127,lp2d29aba1a3r148],[4,2774132604,5163722600,147275189630,194872130112,2879283832,40,21962352620,45364347156,95248590312,131774116520,-20648814657,1106788540,38825840264,2196235262,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r146,lp2d29aba1a3r147,lp2d29aba1a3r122,lp2d29aba1a3r124,lp2d29aba1a3r136,lp2d29aba1a3r148],[36,24967193436,46473503400,174022711216,507515785632,360,329435294100,231010774548,725463192288,177268349856,-163876979693,9961096860,4392470444,172164212520,13177411692,31637704500]⟩]
private theorem lp2d29aba1a3k10:FQ.allOk 16 lp2d29aba1a3c10=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c11:List FQ.C:=[⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r146,lp2d29aba1a3r147,lp2d29aba1a3r124,lp2d29aba1a3r126,lp2d29aba1a3r143,lp2d29aba1a3r148],[4,2774132604,5163722600,81388131770,107022719632,13860460142,40,45364347156,95248590312,65887058660,-20648814657,1106788540,38825840264,32943528930,2196235262,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r146,lp2d29aba1a3r147,lp2d29aba1a3r124,lp2d29aba1a3r148,lp2d29aba1a3r137],[4,2774132604,5163722600,246105776420,194872130112,2879283832,40,21962352620,45364347156,95248590312,131774116520,-20648814657,1106788540,38825840264,3515300500,2196235262]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r146,lp2d29aba1a3r147,lp2d29aba1a3r124,lp2d29aba1a3r148,lp2d29aba1a3r138],[4,2774132604,5163722600,114331660700,63098014392,46803989072,40,21962352620,45364347156,95248590312,43924706040,-20648814657,1106788540,38825840264,3515300500,2196235262]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r146,lp2d29aba1a3r147,lp2d29aba1a3r124,lp2d29aba1a3r144,lp2d29aba1a3r148,lp2d29aba1a3r140],[44,30515458644,56800948600,1554140028070,979588742372,514843879792,440,499007818716,981847435572,658870587400,-227136961227,12174673940,427084242904,6588705786,38668305500,17569882096]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r146,lp2d29aba1a3r147,lp2d29aba1a3r124,lp2d29aba1a3r148,lp2d29aba1a3r141],[12,8322397812,15491167800,364957334720,189294043176,140411967216,120,43924705240,136093041468,285745770936,131774118120,-61946443971,3320365620,116477520792,10545901500,1098117631]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r146,lp2d29aba1a3r147,lp2d29aba1a3r124,lp2d29aba1a3r148,lp2d29aba1a3r142],[24,16644795624,30982335600,817764079920,554286907312,280823934432,240,43924705240,272186082936,571491541872,351397646720,-123892887942,6640731240,232955041584,21091803000,1098117631]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r146,lp2d29aba1a3r147,lp2d29aba1a3r124,lp2d29aba1a3r145,lp2d29aba1a3r148,lp2d29aba1a3r140],[20,13870663020,25818613000,752847712615,535113598160,234019945360,200,226821735780,476242951560,329435293300,-103244073285,5533942700,194129201320,3294352893,17576502500,7686823417]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r110,lp2d29aba1a3r111,lp2d29aba1a3r91,lp2d29aba1a3r112,lp2d29aba1a3r149,lp2d29aba1a3r150,lp2d29aba1a3r115,lp2d29aba1a3r148],[4,2774132604,5163722600,72168761113,270186399401,75322455567,26210037231,40,2757843801,10930977416,20794747417,131171729792,20548416869,1106788540,1634626723,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r86,lp2d29aba1a3r111,lp2d29aba1a3r91,lp2d29aba1a3r112,lp2d29aba1a3r121,lp2d29aba1a3r149,lp2d29aba1a3r150,lp2d29aba1a3r122,lp2d29aba1a3r115,lp2d29aba1a3r148],[4,2774132604,5163722600,78154610470,308838297101,97385205975,40,19225551062,8352886948,147760877084,2736801558,24225541937,1106788540,919281267,1634626723,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r149,lp2d29aba1a3r150,lp2d29aba1a3r122,lp2d29aba1a3r124,lp2d29aba1a3r125,lp2d29aba1a3r148],[12,8322397812,15491167800,167296158740,57519922656,140411967216,120,197661175980,136093041468,417519886656,105871149811,3320365620,4392470524,116477520792,263548233840,10545901500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r149,lp2d29aba1a3r150,lp2d29aba1a3r124,lp2d29aba1a3r127,lp2d29aba1a3r148],[4,2774132604,5163722600,147275189630,194872130112,2879283832,40,21962352620,45364347156,95248590312,131774116520,20648814657,1106788540,38825840264,2196235262,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r149,lp2d29aba1a3r150,lp2d29aba1a3r122,lp2d29aba1a3r124,lp2d29aba1a3r136,lp2d29aba1a3r148],[36,24967193436,46473503400,174022711216,507515785632,360,329435294100,231010774548,725463192288,177268349856,163876979693,9961096860,4392470444,172164212520,13177411692,31637704500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r45,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r112,lp2d29aba1a3r149,lp2d29aba1a3r150,lp2d29aba1a3r124,lp2d29aba1a3r126,lp2d29aba1a3r143,lp2d29aba1a3r148],[4,2774132604,5163722600,81388131770,107022719632,13860460142,40,45364347156,95248590312,65887058660,20648814657,1106788540,38825840264,32943528930,2196235262,3515300500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r149,lp2d29aba1a3r150,lp2d29aba1a3r122,lp2d29aba1a3r124,lp2d29aba1a3r144,lp2d29aba1a3r148],[60,41611989060,77455839000,516982164500,648198467340,600,856531762980,626603838600,1692277082520,53861368740,243845162395,16601828100,13177411492,528526235220,13177411692,52729507500]⟩,⟨[lp2d29aba1a3r82,lp2d29aba1a3r83,lp2d29aba1a3r98,lp2d29aba1a3r84,lp2d29aba1a3r70,lp2d29aba1a3r86,lp2d29aba1a3r123,lp2d29aba1a3r89,lp2d29aba1a3r102,lp2d29aba1a3r91,lp2d29aba1a3r149,lp2d29aba1a3r150,lp2d29aba1a3r122,lp2d29aba1a3r124,lp2d29aba1a3r145,lp2d29aba1a3r148],[4,2774132604,5163722600,37027752129,45409466438,40,65887058660,43969824522,117210942732,1394522634,16988422587,1106788540,732078414,37431317630,1098117641,3515300500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r153,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r154,lp2d29aba1a3r155,lp2d29aba1a3r156,lp2d29aba1a3r157,lp2d29aba1a3r124,lp2d29aba1a3r158,lp2d29aba1a3r159],[12,8322397812,15491167800,272186079096,404378004500,764377968500,263548233840,120,162447864612,4392470524,3320365620,8637851496,10545901500,248251636512,137847665364,5395968749]⟩]
private theorem lp2d29aba1a3k11:FQ.allOk 16 lp2d29aba1a3c11=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c12:List FQ.C:=[⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r96,lp2d29aba1a3r154,lp2d29aba1a3r155,lp2d29aba1a3r156,lp2d29aba1a3r157,lp2d29aba1a3r124,lp2d29aba1a3r160,lp2d29aba1a3r161],[12,8322397812,15491167800,272186079096,404378004500,764377968500,120,162447864612,389248802316,4392470524,3320365620,272186085336,10545901500,248251636512,263548233840,60491089711]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r118,lp2d29aba1a3r153,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r155,lp2d29aba1a3r157,lp2d29aba1a3r124,lp2d29aba1a3r162,lp2d29aba1a3r158,lp2d29aba1a3r163,lp2d29aba1a3r164,lp2d29aba1a3r159],[4,2774132604,5163722600,90728693032,27848345760,90728695112,40,45364347156,1106788540,3515300500,38825840264,4392470524,51707789452,90728694312,92151642240,17160045621]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r118,lp2d29aba1a3r153,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r96,lp2d29aba1a3r155,lp2d29aba1a3r156,lp2d29aba1a3r157,lp2d29aba1a3r124,lp2d29aba1a3r162,lp2d29aba1a3r164,lp2d29aba1a3r161],[4,2774132604,5163722600,90728693032,27848345760,800,40,45364347156,129749599172,1106788540,90728694312,3515300500,38825840264,4392470524,92151642240,5522127957]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r100,lp2d29aba1a3r165,lp2d29aba1a3r96,lp2d29aba1a3r166,lp2d29aba1a3r113,lp2d29aba1a3r167,lp2d29aba1a3r156,lp2d29aba1a3r168],[12,15491167800,359999956960,4268839784,800,800,120,13177411572,19615520676,272186082936,8322397812,397571196928,87813877864,3940614289,3320365620,272186083736,10545901500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r100,lp2d29aba1a3r166,lp2d29aba1a3r113,lp2d29aba1a3r167,lp2d29aba1a3r156,lp2d29aba1a3r169,lp2d29aba1a3r170,lp2d29aba1a3r168],[12,15491167800,359999956960,4268839784,800,800,120,13177411572,19615520676,272186082936,87813877864,3940614289,3320365620,272186083736,397571196928,-8322397812,10545901500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r100,lp2d29aba1a3r166,lp2d29aba1a3r113,lp2d29aba1a3r167,lp2d29aba1a3r156,lp2d29aba1a3r171,lp2d29aba1a3r172,lp2d29aba1a3r168],[12,15491167800,359999956960,4268839784,800,800,120,13177411572,19615520676,272186082936,87813877864,3940614289,3320365620,272186083736,-394797064324,2774132604,10545901500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r100,lp2d29aba1a3r166,lp2d29aba1a3r113,lp2d29aba1a3r167,lp2d29aba1a3r156,lp2d29aba1a3r173,lp2d29aba1a3r174,lp2d29aba1a3r168],[12,15491167800,359999956960,4268839784,800,800,120,13177411572,19615520676,272186082936,87813877864,3940614289,3320365620,272186083736,389248799116,8322397812,10545901500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r100,lp2d29aba1a3r165,lp2d29aba1a3r175,lp2d29aba1a3r176,lp2d29aba1a3r177,lp2d29aba1a3r178,lp2d29aba1a3r94,lp2d29aba1a3r168],[12,146800965904,188641045656,800,800,120,13177411572,19615520676,87813877864,359999960800,8322397812,146800970544,125385113192,6020482571,3320365620,15491167800,10545901500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r70,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r179,lp2d29aba1a3r89,lp2d29aba1a3r90,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r158,lp2d29aba1a3r182,lp2d29aba1a3r183,lp2d29aba1a3r184,lp2d29aba1a3r164,lp2d29aba1a3r124],[3,2080599453,1160,30,3294352893,20886258360,10443129660,47160261414,3940613889,200,38780842089,3872791950,830091405,2636475375,89999990200,5539249491]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r43,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r166,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r158,lp2d29aba1a3r182,lp2d29aba1a3r183,lp2d29aba1a3r184,lp2d29aba1a3r185,lp2d29aba1a3r186,lp2d29aba1a3r187],[3,2080599453,47160262574,30,3294352893,4903880169,1160,3940613889,200,38780842089,3872791950,830091405,2636475375,89999989040,68046520734,68046520934]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r100,lp2d29aba1a3r166,lp2d29aba1a3r158,lp2d29aba1a3r188,lp2d29aba1a3r148,lp2d29aba1a3r189,lp2d29aba1a3r190],[12,8322397812,15491167800,188641050296,800,800,120,13177411572,19615520676,87813873224,359999956160,4640,155123368356,3940614289,3320365620,10545901500,272186083736]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r100,lp2d29aba1a3r166,lp2d29aba1a3r158,lp2d29aba1a3r191,lp2d29aba1a3r97,lp2d29aba1a3r192,lp2d29aba1a3r193],[12,8322397812,15491167800,188641050296,800,800,120,13177411572,19615520676,87813873224,359999956160,4640,155123368356,3940614289,3320365620,10545901500,272186083736]⟩]
private theorem lp2d29aba1a3k12:FQ.allOk 16 lp2d29aba1a3c12=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c13:List FQ.C:=[⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r194,lp2d29aba1a3r153,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r89,lp2d29aba1a3r165,lp2d29aba1a3r155,lp2d29aba1a3r156,lp2d29aba1a3r157,lp2d29aba1a3r124,lp2d29aba1a3r163,lp2d29aba1a3r159],[4,5163722600,86336222508,79154708196,199154696196,4392470524,101401630880,40,4392470524,45364347156,2774132604,1106788540,24466828424,3515300500,38825840264,48691983792,11043338515]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r194,lp2d29aba1a3r153,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r89,lp2d29aba1a3r165,lp2d29aba1a3r96,lp2d29aba1a3r155,lp2d29aba1a3r156,lp2d29aba1a3r157,lp2d29aba1a3r124,lp2d29aba1a3r161],[4,5163722600,86336222508,79154708196,199154696196,4392470524,52709647088,40,4392470524,45364347156,2774132604,97383967584,1106788540,73158812216,3515300500,38825840264,1129657433]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r194,lp2d29aba1a3r153,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r89,lp2d29aba1a3r155,lp2d29aba1a3r157,lp2d29aba1a3r124,lp2d29aba1a3r158,lp2d29aba1a3r196,lp2d29aba1a3r159],[4,2774132604,5163722600,68046519454,792453127302,912453115302,22682173578,272186083736,40,22682173578,45364347156,1106788540,3515300500,38825840264,51707789452,18289703054,17160045621]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r101,lp2d29aba1a3r96,lp2d29aba1a3r154,lp2d29aba1a3r155,lp2d29aba1a3r156,lp2d29aba1a3r157,lp2d29aba1a3r124,lp2d29aba1a3r185,lp2d29aba1a3r197,lp2d29aba1a3r186],[8,5548265208,10327445200,176061417315,441236374846,80,5395968749,132531072568,80772556392,1129657433,2213577080,92094067648,7030601000,14034764608,-201236398846,-5395968749,62482205252]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r194,lp2d29aba1a3r153,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r89,lp2d29aba1a3r154,lp2d29aba1a3r155,lp2d29aba1a3r156,lp2d29aba1a3r157,lp2d29aba1a3r124,lp2d29aba1a3r198,lp2d29aba1a3r170],[8,10327445200,176061417315,201236398846,441236374846,5395968749,132531072568,80,5395968749,97506638910,1129657433,2213577080,92094067648,7030601000,111541403518,-86320821600,-5548265208]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r194,lp2d29aba1a3r153,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r89,lp2d29aba1a3r154,lp2d29aba1a3r155,lp2d29aba1a3r156,lp2d29aba1a3r157,lp2d29aba1a3r124,lp2d29aba1a3r171,lp2d29aba1a3r172],[8,10327445200,176061417315,201236398846,441236374846,5395968749,132531072568,80,5395968749,97506638910,1129657433,2213577080,92094067648,7030601000,111541403518,-84471399864,1849421736]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r194,lp2d29aba1a3r153,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r89,lp2d29aba1a3r154,lp2d29aba1a3r155,lp2d29aba1a3r156,lp2d29aba1a3r157,lp2d29aba1a3r124,lp2d29aba1a3r173,lp2d29aba1a3r174],[8,10327445200,176061417315,201236398846,441236374846,5395968749,132531072568,80,5395968749,97506638910,1129657433,2213577080,92094067648,7030601000,111541403518,80772556392,5548265208]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r195,lp2d29aba1a3r99,lp2d29aba1a3r199,lp2d29aba1a3r101,lp2d29aba1a3r165,lp2d29aba1a3r96,lp2d29aba1a3r155,lp2d29aba1a3r156,lp2d29aba1a3r157,lp2d29aba1a3r200],[36,46473503400,766859085675,651867000230,1682167740617,360,2910096887,33352884383,38378432953,49699151613,596389826556,24967193436,795120373080,9961096860,617761642356,31637704500,3269253446]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r194,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r165,lp2d29aba1a3r96,lp2d29aba1a3r201,lp2d29aba1a3r155,lp2d29aba1a3r202,lp2d29aba1a3r157],[20,25818613000,453643465160,42215659024,35100927384,90728695912,90728695912,200,21962352620,32692534460,257611997496,237085156352,13870663020,299703883232,17753707171,5533942700,272186083736,17576502500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r194,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r165,lp2d29aba1a3r96,lp2d29aba1a3r113,lp2d29aba1a3r167,lp2d29aba1a3r202,lp2d29aba1a3r168],[20,25818613000,453643465160,42215659024,35100927384,90728695912,90728695912,200,21962352620,32692534460,257611997496,237085156352,13870663020,299703883232,51932037771,5533942700,272186083736,17576502500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r194,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r113,lp2d29aba1a3r167,lp2d29aba1a3r202,lp2d29aba1a3r169,lp2d29aba1a3r170,lp2d29aba1a3r168],[20,25818613000,453643465160,42215659024,35100927384,90728695912,90728695912,200,21962352620,32692534460,257611997496,237085156352,51932037771,5533942700,272186083736,299703883232,-13870663020,17576502500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r194,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r113,lp2d29aba1a3r167,lp2d29aba1a3r202,lp2d29aba1a3r171,lp2d29aba1a3r172,lp2d29aba1a3r168],[20,25818613000,453643465160,42215659024,35100927384,90728695912,90728695912,200,21962352620,32692534460,257611997496,237085156352,51932037771,5533942700,272186083736,-295080328892,4623554340,17576502500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r194,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r113,lp2d29aba1a3r167,lp2d29aba1a3r202,lp2d29aba1a3r173,lp2d29aba1a3r174,lp2d29aba1a3r168],[20,25818613000,453643465160,42215659024,35100927384,90728695912,90728695912,200,21962352620,32692534460,257611997496,237085156352,51932037771,5533942700,272186083736,285833220212,13870663020,17576502500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r99,lp2d29aba1a3r89,lp2d29aba1a3r100,lp2d29aba1a3r199,lp2d29aba1a3r165,lp2d29aba1a3r166,lp2d29aba1a3r175,lp2d29aba1a3r176,lp2d29aba1a3r203,lp2d29aba1a3r178,lp2d29aba1a3r149,lp2d29aba1a3r168],[4,5163722600,135397304032,40,4392470524,22152988372,6538506892,42321280584,4392470524,2774132604,73286236892,48933656848,24225155368,52709647088,1106788540,10791768705,3515300500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r99,lp2d29aba1a3r89,lp2d29aba1a3r100,lp2d29aba1a3r199,lp2d29aba1a3r165,lp2d29aba1a3r166,lp2d29aba1a3r175,lp2d29aba1a3r176,lp2d29aba1a3r203,lp2d29aba1a3r204,lp2d29aba1a3r205,lp2d29aba1a3r168],[4,5163722600,135397304032,40,4392470524,22152988372,6538506892,42321280584,4392470524,2774132604,73286236892,48933656848,24225155368,52709647088,7471403085,1106788540,3515300500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r99,lp2d29aba1a3r89,lp2d29aba1a3r100,lp2d29aba1a3r199,lp2d29aba1a3r165,lp2d29aba1a3r166,lp2d29aba1a3r175,lp2d29aba1a3r176,lp2d29aba1a3r203,lp2d29aba1a3r206,lp2d29aba1a3r167,lp2d29aba1a3r168],[4,5163722600,135397304032,40,4392470524,22152988372,6538506892,42321280584,4392470524,2774132604,73286236892,48933656848,24225155368,52709647088,7471403085,1106788540,3515300500]⟩]
private theorem lp2d29aba1a3k13:FQ.allOk 17 lp2d29aba1a3c13=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c14:List FQ.C:=[⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r100,lp2d29aba1a3r96,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r94,lp2d29aba1a3r207,lp2d29aba1a3r208,lp2d29aba1a3r209,lp2d29aba1a3r189],[3,2080599453,68046519774,1067209946,21953469466,30,3294352893,4903880169,68046520734,97312199779,3940613889,200,3872791950,830091405,34023260467,34023260467,2636475375]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r100,lp2d29aba1a3r96,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r210,lp2d29aba1a3r211,lp2d29aba1a3r208,lp2d29aba1a3r212,lp2d29aba1a3r192],[3,2080599453,68046519774,1067209946,21953469466,30,3294352893,4903880169,68046520734,97312199779,3940613889,200,3872791950,830091405,34023260467,34023260467,2636475375]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r100,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r158,lp2d29aba1a3r210,lp2d29aba1a3r183,lp2d29aba1a3r208,lp2d29aba1a3r213,lp2d29aba1a3r192],[3,2080599453,68046519774,1067209946,21953469466,30,3294352893,4903880169,68046520734,3940613889,200,38780842089,3872791950,830091405,34023260467,34023260467,2636475375]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r101,lp2d29aba1a3r214,lp2d29aba1a3r180,lp2d29aba1a3r158,lp2d29aba1a3r182,lp2d29aba1a3r183,lp2d29aba1a3r184,lp2d29aba1a3r164,lp2d29aba1a3r215,lp2d29aba1a3r216,lp2d29aba1a3r217],[4,2774132604,82555559417,14771331976,40,2757843801,98077604180,58036159852,37946687112,51707789452,5163722600,1106788540,3515300500,105228656024,1634626723,139767496802,8173133615]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r158,lp2d29aba1a3r182,lp2d29aba1a3r183,lp2d29aba1a3r208,lp2d29aba1a3r184,lp2d29aba1a3r185,lp2d29aba1a3r186,lp2d29aba1a3r213],[3,2080599453,68046519774,20886259520,30,3294352893,4903880169,3940613889,200,38780842089,3872791950,830091405,34023260467,2636475375,69113730680,68046520734,34023260467]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r118,lp2d29aba1a3r29,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r96,lp2d29aba1a3r218,lp2d29aba1a3r219,lp2d29aba1a3r220,lp2d29aba1a3r146,lp2d29aba1a3r94,lp2d29aba1a3r221,lp2d29aba1a3r168],[60,41611989060,1085898415088,156922681288,550063960784,600,65887057860,98077603380,267917236752,542949217144,860345553292,275031980392,7114731640,-817981197536,157219059641,77455839000,16601828100,52729507500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r89,lp2d29aba1a3r199,lp2d29aba1a3r96,lp2d29aba1a3r218,lp2d29aba1a3r220,lp2d29aba1a3r188,lp2d29aba1a3r148,lp2d29aba1a3r189,lp2d29aba1a3r164,lp2d29aba1a3r222],[12,8322397812,15491167800,155303357216,33337682200,77651682928,120,13177411572,19615520676,77651680528,77831675628,38825841464,-116477521992,23353534621,3320365620,10545901500,127044917616,78056880416]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r96,lp2d29aba1a3r166,lp2d29aba1a3r218,lp2d29aba1a3r220,lp2d29aba1a3r223,lp2d29aba1a3r94,lp2d29aba1a3r116,lp2d29aba1a3r224],[20,13870663020,418542537776,7114731640,181457391824,200,21962352620,32692534460,90728691912,181457387824,285833220212,55627768528,90728695912,-272186083736,51932037771,25818613000,5533942700,17576502500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r199,lp2d29aba1a3r166,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r226,lp2d29aba1a3r158,lp2d29aba1a3r227,lp2d29aba1a3r94,lp2d29aba1a3r205,lp2d29aba1a3r215,lp2d29aba1a3r228,lp2d29aba1a3r229,lp2d29aba1a3r164],[12,8322397812,120,1506781668,69871260592,26209454320,238535602228,705595477280,12723699376,612171914004,-115779248487,15491167800,3320365620,11670629904,10545901500,27066998940,213024451584]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r199,lp2d29aba1a3r166,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r226,lp2d29aba1a3r158,lp2d29aba1a3r227,lp2d29aba1a3r94,lp2d29aba1a3r205,lp2d29aba1a3r228,lp2d29aba1a3r230],[12,8322397812,657445484592,522225232368,120,13177411572,77651680528,442461920896,44025103828,67601042528,90527898736,114225038100,-22414209255,15491167800,3320365620,10545901500,19615520676]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r166,lp2d29aba1a3r220,lp2d29aba1a3r158,lp2d29aba1a3r227,lp2d29aba1a3r94,lp2d29aba1a3r205,lp2d29aba1a3r124,lp2d29aba1a3r231,lp2d29aba1a3r232,lp2d29aba1a3r228,lp2d29aba1a3r233],[20,13870663020,3949846896304,6978994759184,200,226821735780,6218064276504,2268217369800,4794973686860,-900719257305,25818613000,5533942700,194129201320,1360930422680,90728694712,17576502500,159495036804]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r118,lp2d29aba1a3r194,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r96,lp2d29aba1a3r220,lp2d29aba1a3r94,lp2d29aba1a3r205,lp2d29aba1a3r124,lp2d29aba1a3r231,lp2d29aba1a3r228,lp2d29aba1a3r234,lp2d29aba1a3r164,lp2d29aba1a3r235],[3,2080599453,17428019966,3458237794,46677885319,30,34023260367,3956428741,-21368635415,3872791950,830091405,29119380198,25309249904,2636475375,3294352893,61232503302,3940613889]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r118,lp2d29aba1a3r194,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r220,lp2d29aba1a3r158,lp2d29aba1a3r227,lp2d29aba1a3r94,lp2d29aba1a3r205,lp2d29aba1a3r124,lp2d29aba1a3r232,lp2d29aba1a3r228,lp2d29aba1a3r164,lp2d29aba1a3r236],[2,1387066302,45364346516,14680765826,11700997268,20,22682173578,-719820958,24414252810,836724321,2581861300,553394270,19412920132,1098117631,1757650250,45319228174,44644526598]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r135,lp2d29aba1a3r220,lp2d29aba1a3r226,lp2d29aba1a3r158,lp2d29aba1a3r227,lp2d29aba1a3r94,lp2d29aba1a3r205,lp2d29aba1a3r232,lp2d29aba1a3r228,lp2d29aba1a3r185,lp2d29aba1a3r197,lp2d29aba1a3r186],[4,2774132604,90728693032,88887567116,40,6538506892,28323375816,59526035464,108354541084,-20648814657,5163722600,1106788540,2196235262,3515300500,-206991720972,6361023196,90728694312]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r194,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r158,lp2d29aba1a3r227,lp2d29aba1a3r94,lp2d29aba1a3r205,lp2d29aba1a3r124,lp2d29aba1a3r237,lp2d29aba1a3r238,lp2d29aba1a3r228,lp2d29aba1a3r164],[4,2774132604,271885081502,1439641916,40,45364347156,51725370352,131774116520,108354541084,-20648814657,5163722600,1106788540,38825840264,48344116114,2196235262,3515300500,212268809354]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r166,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r158,lp2d29aba1a3r227,lp2d29aba1a3r94,lp2d29aba1a3r205,lp2d29aba1a3r124,lp2d29aba1a3r239,lp2d29aba1a3r240,lp2d29aba1a3r228],[12,8322397812,363149959484,733666204248,120,136093041468,1093666168248,335193857764,931056663936,676461265172,-127833501831,15491167800,3320365620,116477520792,140411967216,13177411572,10545901500]⟩]
private theorem lp2d29aba1a3k14:FQ.allOk 17 lp2d29aba1a3c14=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c15:List FQ.C:=[⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r199,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r226,lp2d29aba1a3r158,lp2d29aba1a3r206,lp2d29aba1a3r241,lp2d29aba1a3r215,lp2d29aba1a3r168],[12,8322397812,15491167800,113636706870,213280781721,267556861535,120,8273531403,74382427082,125756439978,335679825100,57835364276,323457258644,61645250607,3320365620,4903880169,10545901500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r194,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r166,lp2d29aba1a3r220,lp2d29aba1a3r158,lp2d29aba1a3r206,lp2d29aba1a3r241,lp2d29aba1a3r124,lp2d29aba1a3r231,lp2d29aba1a3r232,lp2d29aba1a3r168],[4,2774132604,5163722600,120090224684,87939650044,53165012268,40,45364347156,148413602580,28323375816,108354541084,20648814657,1106788540,38825840264,59526035464,2196235262,3515300500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r166,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r226,lp2d29aba1a3r242,lp2d29aba1a3r158,lp2d29aba1a3r206,lp2d29aba1a3r241,lp2d29aba1a3r124,lp2d29aba1a3r238,lp2d29aba1a3r168],[4,2774132604,5163722600,223540965388,40,45364347156,95248590312,21706244636,43156381288,17169025732,14289741900,108354541084,20648814657,1106788540,38825840264,2196235262,3515300500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r166,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r158,lp2d29aba1a3r206,lp2d29aba1a3r241,lp2d29aba1a3r124,lp2d29aba1a3r239,lp2d29aba1a3r240,lp2d29aba1a3r168],[12,8322397812,15491167800,363149959484,733666204248,120,136093041468,1093666168248,335193857764,931056663936,676461265172,127833501831,3320365620,116477520792,140411967216,13177411572,10545901500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r199,lp2d29aba1a3r166,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r226,lp2d29aba1a3r158,lp2d29aba1a3r167,lp2d29aba1a3r243,lp2d29aba1a3r215,lp2d29aba1a3r168],[12,8322397812,15491167800,381193568405,213280781721,120,8273531403,74382427082,267556861535,125756439978,335679825100,57835364276,323457258644,3320365620,61645250607,4903880169,10545901500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r194,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r166,lp2d29aba1a3r220,lp2d29aba1a3r158,lp2d29aba1a3r167,lp2d29aba1a3r243,lp2d29aba1a3r124,lp2d29aba1a3r231,lp2d29aba1a3r232,lp2d29aba1a3r168],[4,2774132604,5163722600,87939650044,120090224684,53165012268,40,45364347156,28323377896,28323375816,108354541084,1106788540,20648814657,38825840264,59526035464,2196235262,3515300500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r166,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r226,lp2d29aba1a3r242,lp2d29aba1a3r158,lp2d29aba1a3r167,lp2d29aba1a3r243,lp2d29aba1a3r124,lp2d29aba1a3r238,lp2d29aba1a3r168],[4,2774132604,5163722600,223540965388,40,45364347156,95248590312,21706244636,43156381288,17169025732,14289741900,108354541084,1106788540,20648814657,38825840264,2196235262,3515300500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r166,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r158,lp2d29aba1a3r167,lp2d29aba1a3r243,lp2d29aba1a3r124,lp2d29aba1a3r239,lp2d29aba1a3r240,lp2d29aba1a3r168],[12,8322397812,15491167800,363149959484,733666204248,120,136093041468,1093666168248,335193857764,931056663936,676461265172,3320365620,127833501831,116477520792,140411967216,13177411572,10545901500]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r166,lp2d29aba1a3r218,lp2d29aba1a3r220,lp2d29aba1a3r198,lp2d29aba1a3r170,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r244],[20,25818613000,418542537776,7114731640,181457391824,200,21962352620,32692534460,90728691912,181457387824,55627768528,90728695912,-272186083736,-299703883232,-13870663020,5533942700,17576502500,51932037771]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r166,lp2d29aba1a3r218,lp2d29aba1a3r220,lp2d29aba1a3r198,lp2d29aba1a3r170,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r245,lp2d29aba1a3r94],[20,418542537776,7114731640,181457391824,200,21962352620,32692534460,90728691912,181457387824,55627768528,90728695912,-272186083736,-299703883232,-13870663020,5533942700,17576502500,51932037771,25818613000]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r166,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r198,lp2d29aba1a3r170,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r246,lp2d29aba1a3r247,lp2d29aba1a3r186,lp2d29aba1a3r248],[12,15491167800,4810276368,329670471536,120,13177411572,35139768832,48317176564,158128941264,269790146816,-8322397812,3320365620,10545901500,22414209255,245831259792,272186082936,19615520676]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r99,lp2d29aba1a3r166,lp2d29aba1a3r220,lp2d29aba1a3r242,lp2d29aba1a3r198,lp2d29aba1a3r170,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r246,lp2d29aba1a3r215,lp2d29aba1a3r164,lp2d29aba1a3r249],[20,25818613000,15890014307,200,13789219005,371912135410,306067376448,54654887080,120240752376,834941067904,-13870663020,5533942700,17576502500,102742084345,8173133615,278042549245,464574449776]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r166,lp2d29aba1a3r220,lp2d29aba1a3r198,lp2d29aba1a3r170,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r246,lp2d29aba1a3r124,lp2d29aba1a3r231,lp2d29aba1a3r232,lp2d29aba1a3r250],[20,25818613000,3949846896304,6978994759184,200,226821735780,6218064276504,2268217369800,4781103023840,-13870663020,5533942700,17576502500,900719257305,194129201320,1360930422680,90728694712,159495036804]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r166,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r198,lp2d29aba1a3r170,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r246,lp2d29aba1a3r124,lp2d29aba1a3r232,lp2d29aba1a3r247,lp2d29aba1a3r164,lp2d29aba1a3r251],[8,10327445200,80,90728694312,102588974585,14621970427,175698822560,390777077108,-5548265208,2213577080,7030601000,41297629314,77651680528,4392470524,269424390222,137411001415,87908206039]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r220,lp2d29aba1a3r198,lp2d29aba1a3r170,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r124,lp2d29aba1a3r231,lp2d29aba1a3r252,lp2d29aba1a3r164,lp2d29aba1a3r253,lp2d29aba1a3r254],[3,3872791950,17428019966,3458237794,30,34023260367,-21368635415,-6037028194,-2080599453,830091405,2636475375,29119380198,25309249904,3294352893,61232503302,46677885319,3940613889]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r220,lp2d29aba1a3r198,lp2d29aba1a3r170,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r124,lp2d29aba1a3r231,lp2d29aba1a3r232,lp2d29aba1a3r164,lp2d29aba1a3r253,lp2d29aba1a3r255],[2,2581861300,40901816804,19143295538,20,22682173578,395811470,25258451364,-1387066302,553394270,1757650250,19412920132,2231264856,1098117631,38625433606,12816629696,41297629314]⟩]
private theorem lp2d29aba1a3k15:FQ.allOk 17 lp2d29aba1a3c15=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c16:List FQ.C:=[⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r135,lp2d29aba1a3r220,lp2d29aba1a3r226,lp2d29aba1a3r198,lp2d29aba1a3r170,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r246,lp2d29aba1a3r232,lp2d29aba1a3r185,lp2d29aba1a3r197,lp2d29aba1a3r186],[4,5163722600,90728693032,88887567116,40,6538506892,28323375816,59526035464,105580408480,-2774132604,1106788540,3515300500,20648814657,2196235262,-206991720972,6361023196,90728694312]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r194,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r198,lp2d29aba1a3r170,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r246,lp2d29aba1a3r124,lp2d29aba1a3r238,lp2d29aba1a3r164,lp2d29aba1a3r1],[4,5163722600,126852733160,1439641916,40,45364347156,51725370352,131774116520,105580408480,-2774132604,1106788540,3515300500,20648814657,38825840264,2196235262,163924693240,96688232228]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r45,lp2d29aba1a3r118,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r166,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r198,lp2d29aba1a3r170,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r246,lp2d29aba1a3r124,lp2d29aba1a3r239,lp2d29aba1a3r240],[12,15491167800,733666204248,363149959484,120,136093041468,730516208764,335193857764,931056663936,668138867360,-8322397812,3320365620,10545901500,127833501831,116477520792,140411967216,13177411572]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r93,lp2d29aba1a3r89,lp2d29aba1a3r166,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r198,lp2d29aba1a3r170,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r246,lp2d29aba1a3r124,lp2d29aba1a3r239,lp2d29aba1a3r240],[12,15491167800,363149959484,733666204248,120,136093041468,1093666168248,335193857764,931056663936,668138867360,-8322397812,3320365620,10545901500,127833501831,116477520792,140411967216,13177411572]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r166,lp2d29aba1a3r218,lp2d29aba1a3r220,lp2d29aba1a3r171,lp2d29aba1a3r172,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r256],[20,25818613000,418542537776,7114731640,181457391824,200,21962352620,32692534460,90728691912,181457387824,55627768528,90728695912,-272186083736,-295080328892,4623554340,5533942700,17576502500,51932037771]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r218,lp2d29aba1a3r220,lp2d29aba1a3r226,lp2d29aba1a3r171,lp2d29aba1a3r172,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r257,lp2d29aba1a3r94],[28,541457338064,9960624296,187287026320,280,30747293668,45769548244,93643507560,242914789248,93643513160,-336558302408,55627768528,-324108030804,6472976076,7747519780,24607103500,56016522321,36146058200]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r45,lp2d29aba1a3r93,lp2d29aba1a3r195,lp2d29aba1a3r89,lp2d29aba1a3r199,lp2d29aba1a3r166,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r226,lp2d29aba1a3r171,lp2d29aba1a3r172,lp2d29aba1a3r116,lp2d29aba1a3r224,lp2d29aba1a3r258],[12,15491167800,657445484592,522225232368,120,13177411572,19615520676,77651680528,442461920896,44025103828,67601042528,90527898736,108676772892,2774132604,3320365620,10545901500,22414209255]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r152,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r195,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r225,lp2d29aba1a3r220,lp2d29aba1a3r226,lp2d29aba1a3r173,lp2d29aba1a3r174,lp2d29aba1a3r116,lp2d29aba1a3r224],[8,10327445200,167034606680,2689063402,80,7471403085,13077013784,1313537963,22251729144,67903039256,13109241421,-27261777030,43024234186,3544940840,5548265208,2213577080,7030601000]⟩]
private theorem lp2d29aba1a3k16:FQ.allOk 17 lp2d29aba1a3c16=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c17:List FQ.C:=[⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r194,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r96,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r94,lp2d29aba1a3r207,lp2d29aba1a3r259,lp2d29aba1a3r260,lp2d29aba1a3r189],[10,6935331510,226821732580,21107829512,17550463692,100,10981176310,16346267230,128805998748,118542578176,142916610106,13135379630,45364347956,12909306500,2766971350,34023260467,34023260467,8788251250]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r194,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r96,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r210,lp2d29aba1a3r211,lp2d29aba1a3r259,lp2d29aba1a3r261,lp2d29aba1a3r192],[10,6935331510,226821732580,21107829512,17550463692,100,10981176310,16346267230,128805998748,118542578176,142916610106,13135379630,45364347956,12909306500,2766971350,34023260467,34023260467,8788251250]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r194,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r96,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r210,lp2d29aba1a3r183,lp2d29aba1a3r259,lp2d29aba1a3r262,lp2d29aba1a3r192],[10,6935331510,226821732580,21107829512,17550463692,100,10981176310,16346267230,128805998748,118542578176,142916610106,13135379630,45364347956,12909306500,2766971350,34023260467,34023260467,8788251250]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r89,lp2d29aba1a3r199,lp2d29aba1a3r90,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r263,lp2d29aba1a3r264,lp2d29aba1a3r158,lp2d29aba1a3r183,lp2d29aba1a3r259,lp2d29aba1a3r184],[3,2080599453,52745577840,16368151680,30,3294352893,1767842469,3136037700,15491167800,15300941934,3940613889,5163722800,26926966000,3872791950,7798506489,830091405,3872791950,2636475375]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r265,lp2d29aba1a3r179,lp2d29aba1a3r90,lp2d29aba1a3r266,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r158,lp2d29aba1a3r182,lp2d29aba1a3r183,lp2d29aba1a3r184,lp2d29aba1a3r164,lp2d29aba1a3r267,lp2d29aba1a3r186],[3,2080599453,30,3294352893,580,20886259520,47160260254,580,3940613889,200,38780842089,3872791950,830091405,2636475375,89999990200,4903880169,20886260480]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r107,lp2d29aba1a3r29,lp2d29aba1a3r85,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r100,lp2d29aba1a3r165,lp2d29aba1a3r166,lp2d29aba1a3r180,lp2d29aba1a3r268,lp2d29aba1a3r169,lp2d29aba1a3r269,lp2d29aba1a3r270,lp2d29aba1a3r208,lp2d29aba1a3r213,lp2d29aba1a3r271],[3,88932779294,200,200,30,3294352893,4903880169,1067209946,69113730680,2080599453,20886259520,3940614289,3872791950,9843825024,2636475375,830091405,31532986252,22387243552,2490274215]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r89,lp2d29aba1a3r100,lp2d29aba1a3r90,lp2d29aba1a3r165,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r263,lp2d29aba1a3r169,lp2d29aba1a3r269,lp2d29aba1a3r270,lp2d29aba1a3r272,lp2d29aba1a3r273,lp2d29aba1a3r271],[3,36589614706,10722807916,30,3294352893,4903880169,26781855328,31456905068,2080599453,3940613889,200,31609067436,9843825024,2636475375,830091405,3872791950,5272950750,2490274215]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r83,lp2d29aba1a3r152,lp2d29aba1a3r43,lp2d29aba1a3r29,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r266,lp2d29aba1a3r274,lp2d29aba1a3r218,lp2d29aba1a3r220,lp2d29aba1a3r158,lp2d29aba1a3r191,lp2d29aba1a3r97,lp2d29aba1a3r192,lp2d29aba1a3r164,lp2d29aba1a3r275,lp2d29aba1a3r186],[4,2774132604,5163722600,62880346472,1440,40,4392470524,6538506892,640,640,720,-1360,51707786732,1313538323,1106788540,3515300500,119999985120,90728692312,90728694312]⟩]
private theorem lp2d29aba1a3k17:FQ.allOk 18 lp2d29aba1a3c17=true:=by decide +kernel
@[reducible] private noncomputable def lp2d29aba1a3c18:List FQ.C:=[⟨[lp2d29aba1a3r151,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r194,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r165,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r94,lp2d29aba1a3r264,lp2d29aba1a3r169,lp2d29aba1a3r276,lp2d29aba1a3r277,lp2d29aba1a3r259,lp2d29aba1a3r278],[10,226821732580,21107829512,17550463692,100,10981176310,16346267230,128805998748,118542578176,6935331510,13135379630,45364347956,4763462583,8145843917,149851941616,8788251250,2766971350,25722346417,8300914050]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r100,lp2d29aba1a3r199,lp2d29aba1a3r165,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r263,lp2d29aba1a3r264,lp2d29aba1a3r169,lp2d29aba1a3r276,lp2d29aba1a3r277,lp2d29aba1a3r259,lp2d29aba1a3r279],[1,22682173258,1865580728,10,1098117631,1634626723,14051135886,150338664,12194323600,693533151,1313537963,4064774600,698118168,1290930650,15475598608,878825125,276697135,3048580900,830091405]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r165,lp2d29aba1a3r166,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r264,lp2d29aba1a3r169,lp2d29aba1a3r280,lp2d29aba1a3r270,lp2d29aba1a3r279,lp2d29aba1a3r281,lp2d29aba1a3r259],[3,98657892434,26693289580,30,3294352893,4903880169,8310273246,25452264660,2080599453,30611372660,3940613889,8484088420,3872791950,35296089684,2636475375,830091405,12813039917,7540089167,6363066165]⟩,⟨[lp2d29aba1a3r151,lp2d29aba1a3r107,lp2d29aba1a3r43,lp2d29aba1a3r93,lp2d29aba1a3r87,lp2d29aba1a3r135,lp2d29aba1a3r88,lp2d29aba1a3r199,lp2d29aba1a3r90,lp2d29aba1a3r165,lp2d29aba1a3r180,lp2d29aba1a3r181,lp2d29aba1a3r263,lp2d29aba1a3r264,lp2d29aba1a3r169,lp2d29aba1a3r280,lp2d29aba1a3r270,lp2d29aba1a3r282,lp2d29aba1a3r259],[3,57726126270,11387603250,30,3294352893,4903880169,18630666750,25452264660,10320393504,2080599453,3940613889,8484088420,15305686330,3872791950,35296089684,2636475375,830091405,5272950750,6363066165]⟩]
private theorem lp2d29aba1a3k18:FQ.allOk 19 lp2d29aba1a3c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x97y0r12:MixRules62 .psi 512 ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d29aba1a3k7 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos un ut ue ezr z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d29aba1a3k7 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos un ut ue ezr z0x0 z0x1 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp2d29aba1a3k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp2d29aba1a3k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (258) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.cz h.pay.floor ezr erz z0x0 z0x1 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.pay.floor ez ezr erz z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp2d29aba1a3k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz av ez ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 av ez ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw z0x0 z0x1 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz ut ez ezr hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 3 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 3 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 3 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.limit ut ez ezr z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.limit ut ez ezr z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.limit ut ez ezr z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp2d29aba1a3k5 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp2d29aba1a3k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor ez ezr az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp2d29aba1a3k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp2d29aba1a3k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp2d29aba1a3k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp2d29aba1a3k5 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp2d29aba1a3k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp2d29aba1a3k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d29aba1a3k7 2 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos um ut uv uk ez kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d29aba1a3k7 3 ζ h.q.hc h.q.hL h.q.hi h.pay.pos um ut uv uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp2d29aba1a3k7 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos ut uv uk ez kwz z0x1 d0x0 d0x1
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
     ·rcases step53 p (20429) with d3x0|d3x0
      ·rcases step53 w (-5126) with d4x0|d4x0
       ·exact False.elim (FQ.f7 lp2d29aba1a3k4 0 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.pay.floor ie d3x0 d4x0)
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 0 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut cm z0x1 d0x0 d1x1 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 1 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut cm hg z0x1 d0x0 d1x1 d2x0 d5x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases step53 w (-5126) with d5x0|d5x0
        ·rcases step53 p (20433) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut z0x1 d1x1 d2x0 d4x0 d6x0 d7x0
          ·exact False.elim (FQ.f8 lp2d29aba1a3k5 3 h.q.hv.1 h.q.hv.2 ut lf d2x0 d5x0 d6x0 d7x0)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k11 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK h.cz ut lf z0x1 d0x0 d1x1 d2x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k12 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut hg lf z0x1 d0x0 d1x1 d2x0 d5x0 d7x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k12 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.cz ut z0x1 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k12 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.cz ut hg z0x1 d0x0 d1x1 d2x0 d3x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.cz h.pay.floor uk hg lf z0x1 d0x0 d1x1 d2x0 d6x0 d6x1 d6x5
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 4 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 5 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 6 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 7 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.pos h.pay.floor um av uk cm hg z0x1 d0x0 d1x1 d2x2
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k12 3 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp2d29aba1a3k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k12 4 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k12 5 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k12 6 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 9 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp2d29aba1a3k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 10 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 11 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 12 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp2d29aba1a3k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k12 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm gr her z0x0 z0x2 d0x1 d1x2
    ·exact False.elim (FQ.f3 lp2d29aba1a3k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp2d29aba1a3k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 13 ζ h.q.hL h.q.he.2 h.cz h.pay.floor um ut uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 14 ζ h.q.hL h.q.he.2 h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k13 15 ζ h.q.hL h.q.he.2 h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x1 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp2d29aba1a3k17 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hg hk hs hL wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.pos h.pay.pole.1 uv hg hk hs hL wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp2d29aba1a3k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp2d29aba1a3k17 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hg hk hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.pos h.pay.pole.1 uv hg hk hs wax1 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp2d29aba1a3k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp2d29aba1a3k17 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hg hk hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.pos h.pay.pole.1 uv hk hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp2d29aba1a3k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp2d29aba1a3k17 3 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 ut av ue hk hs rv lmu g0x0 wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k12 8 ζ h.q.hc h.q.hr h.cz h.pay.pos re ut ue hk hs g0x0 wax0 wax2 d2x2 d3x0 d4x0
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2d29aba1a3k17 4 ζ h.q.hc h.cz h.pay.pos h.oddLimit re ue yn hk hs g0x0 wax0 wax2 d2x2 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.cz h.pay.pos uk ur hk g0x0 wax0 wax2 d2x2 d3x0 d4x1 d5x0 d5x2
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.cz h.pay.pos h.pay.pole.1 hk hs g0x0 wax0 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lp2d29aba1a3k1 3 h.q.he.2 vr d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k12 9 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 ie hk hs g0x0 wax0 wax2 d2x2 d3x0 d3x5 d5x0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp2d29aba1a3k18 0 ζ h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av cm hk hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp2d29aba1a3k18 1 ζ h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 un uv av cm hk hs rv lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp2d29aba1a3k18 2 ζ h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 un av cm ie hk hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2d29aba1a3k17 5 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm ie hk lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp2d29aba1a3k18 3 ζ h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 un av ue cm hk hs rv lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2d29aba1a3k17 6 ζ h.q.he.2 h.q.hi h.cz h.pay.pos ut uv ue cm hk hs rv g0x0 y2 y d1x0 d1x1 d2x0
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
   ·exact False.elim (FQ.f8 lp2d29aba1a3k5 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp2d29aba1a3k5 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la hw high.eq wax0 wax1 wax2 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (230) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (229) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp2d29aba1a3k6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x1 d2x0 d3x0
      ·exact False.elim (FQ.f6 lp2d29aba1a3k3 0 h.q.he.2 hg high.eq wax0 d1x0 d2x1 d2x3)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k12 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv ie g0x0 wax0 wax1 d0x1 d1x0
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (179) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (178) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp2d29aba1a3k6 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d3x0)
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp2d29aba1a3k17 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 yn ya la high.eq g0x0 wax0 wax2 d0x2 d2x0 d3x0 d4x0
        ·exact False.elim (FQ.f9 lp2d29aba1a3k6 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d1x0 d4x2)
      ·exact False.elim (FQ.f6 lp2d29aba1a3k3 1 h.q.he.2 hg high.eq wax0 d1x0 d2x1 d2x3)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp2d29aba1a3k12 11 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv ie g0x0 wax0 wax2 d0x2 d1x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp2d29aba1a3k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.modT (by decide) (174) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 8 ζ h.q.hc h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0
        ·exact False.elim (FQ.f1 lp2d29aba1a3k0 0 d0x0 d4x4)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 9 ζ h.q.hc h.q.he.2 h.q.hv.1 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d2x2 d3x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases step53 p (1653) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 k (426) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 11 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.cz ut hg high.eq wax1 wax2 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 12 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 13 ζ h.q.hc h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d3x0 d3x1 d3x5
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 14 ζ h.q.hc h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0
      ·exact False.elim (FQ.f6 lp2d29aba1a3k3 2 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k14 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp2d29aba1a3k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.cz ut ie high.eq g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 2 ζ h.q.hc h.q.hL h.q.he.2 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp2d29aba1a3k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.cz ut ie high.eq g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 6 ζ h.q.hc h.q.hL h.q.he.2 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 8 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 9 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp2d29aba1a3k0 0 d1x0 d2x0)
     ·rcases splitGap53 h.q.hp (by decide) (340) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp2d29aba1a3k3 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 T (355) with d6x0|d6x0
         ·linarith only[h.q.hL,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d2x1,d3x0,d4x0,d5x0,d6x0]
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 10 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.pay.floor ie lm high.eq g0x0 g0x1 y y2 d0x0 d3x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
         ·exact False.elim (FQ.f6 lp2d29aba1a3k3 4 h.q.he.2 h.q.hv.1 h.q.hv.2 lm g0x0 d5x2 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 11 ζ h.q.hL h.q.hv.2 h.cz h.pay.floor um ie high.eq high.w5 g0x0 g0x1 y y2 d0x0 d2x1 d4x0 d6x0
       ·exact False.elim (FQ.f1 lp2d29aba1a3k0 0 d1x0 d4x4)
    ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp2d29aba1a3k3 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0)
     ·rcases step53 p (798) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 12 ζ h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x2 d1x3 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 13 ζ h.q.hL h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x3 d2x0 d4x0 d5x0
        ·rcases step53 k (725) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 14 ζ h.q.hL h.q.he.2 h.q.hv.2 h.cz ut high.eq g0x0 g0x1 y y2 d1x0 d1x2 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k15 15 ζ h.q.hL h.q.he.2 h.q.hv.2 h.cz ut high.eq g0x0 g0x1 y y2 d1x0 d1x2 d1x3 d4x0 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k16 0 ζ h.q.hL h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x3 d4x0 d4x1 d4x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k16 1 ζ h.q.hL h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x3 d2x0 d3x0
      ·exact False.elim (FQ.f3 lp2d29aba1a3k2 4 h.q.he.2 d1x1 d2x0 d3x0)
     ·exact False.elim (FQ.f6 lp2d29aba1a3k3 2 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k16 2 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k16 3 ζ h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k16 4 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k16 5 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av la high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k16 6 ζ h.q.hL h.q.he.2 h.q.hv.1 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp2d29aba1a3k16 7 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 h.pay.floor un av lm high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
