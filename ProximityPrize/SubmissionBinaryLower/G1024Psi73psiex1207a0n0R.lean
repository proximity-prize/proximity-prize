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
private noncomputable def fg73r2:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fg73r3:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def fg73r4:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 409))
private noncomputable def fg73r5:FQ.R:=.le (.add (.k 819) (.k 1)) (.v 0)
private noncomputable def fg73r6:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r7:FQ.R:=.le (.add (.k 819) (.k 1)) (.v 1)
private noncomputable def fg73r8:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 409))
private noncomputable def fg73r9:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fg73r10:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r11:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r12:FQ.R:=.le (.v 0) (.sub (.v 1) (.mul (2) (.v 2)))
private noncomputable def fg73r13:FQ.R:=.le (.add (.sub (.v 1) (.mul (2) (.v 2))) (.k 1)) (.v 0)
private noncomputable def fg73r14:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 1024))
private noncomputable def fg73r15:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 1024))
private noncomputable def fg73r16:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fg73r17:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 1024))
private noncomputable def fg73r18:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r19:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 1024)
private noncomputable def fg73r20:FQ.R:=.le (.mul (2) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r21:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 1024)
private noncomputable def fg73r22:FQ.R:=.le (.mul (5) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r23:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r24:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 0)) (.v 1))
private noncomputable def fg73r25:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r26:FQ.R:=.le (.v 3) (.k 820)
private noncomputable def fg73r27:FQ.R:=.le (.k 1024) (.v 4)
private noncomputable def fg73r28:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 3))
private noncomputable def fg73r29:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 3)) (.v 1))) (.mul (4) (.k 1024))
private noncomputable def fg73r30:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r31:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r32:FQ.R:=.le (.v 3) (.k 613)
private noncomputable def fg73r33:FQ.R:=.le (.add (.k 818) (.k 1)) (.v 5)
private noncomputable def fg73r34:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r35:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r36:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (4) (.k 1024))
private noncomputable def fg73r37:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def fg73r38:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r39:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul (2) (.k 340))
private noncomputable def fg73r40:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r41:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r42:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r43:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r44:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r45:FQ.R:=.le (.v 4) (.add (.v 5) (.v 1))
private noncomputable def fg73r46:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r47:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 7)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 1))) (.k 1))
private noncomputable def fg73r48:FQ.R:=.le (.sub (.mul (2) (.v 4)) (.mul (2) (.v 1))) (.v 7)
private noncomputable def fg73r49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.k 1024)
private noncomputable def fg73r50:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r51:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r52:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r53:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r54:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r55:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r56:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 1024))
private noncomputable def fg73r57:FQ.R:=.le (.k 1024) (.v 2)
private noncomputable def fg73r58:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r59:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r60:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 1024))
private noncomputable def fg73r61:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r62:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r63:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r64:FQ.R:=.le (.k 1024) (.v 7)
private noncomputable def fg73r65:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r66:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r67:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fg73r68:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 6))) (.v 0)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r69:FQ.R:=.le (.v 4) (.k 819)
private noncomputable def fg73r70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 1))) (.mul (4) (.k 1024))
private noncomputable def fg73r71:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def fg73r72:FQ.R:=.le (.add (.v 6) (.v 4)) (.k 1)
private noncomputable def fg73r73:FQ.R:=.le (.v 3) (.k 818)
private noncomputable def fg73r74:FQ.R:=.le (.k 1024) (.v 1)
private noncomputable def fg73r75:FQ.R:=.le (.add (.sub (.mul (4) (.v 4)) (.mul (3) (.v 6))) (.v 5)) (.sub (.mul (2) (.v 7)) (.v 0))
private noncomputable def fg73r76:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 0))) (.mul (4) (.k 1024))
private noncomputable def fg73r77:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fg73r78:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def fg73r79:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 5)) (.v 7))
private noncomputable def fg73r80:FQ.R:=.le (.v 7) (.k 819)
private noncomputable def fg73r81:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (4) (.k 1024))
private noncomputable def fg73r82:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def fg73r83:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r84:FQ.R:=.eq (.v 1) (.k 1024)
private noncomputable def fg73r85:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r86:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 5)) (.mul (2) (.v 3)))
private noncomputable def fg73r87:FQ.R:=.le (.v 6) (.k 853)
private noncomputable def fg73r88:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def fg73r89:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def fg73r90:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.v 2)) (.v 3))) (.mul (15) (.v 3))) (.mul (42) (.v 4))) (.k 31)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 4))))) (.mul (2) (.v 6))
private noncomputable def fg73r91:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 0)
private noncomputable def fg73r92:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul (6) (.k 1024))
private noncomputable def fg73r93:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r94:FQ.R:=.le (.v 6) (.k 3394)
private noncomputable def fg73r95:FQ.R:=.eq (.v 8) (.k 1024)
private noncomputable def fg73r96:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 7)) (.v 1)) (.k 1)) (.v 3)) (.v 2)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def fg73r97:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 8)) (.v 2)) (.v 7))
private noncomputable def fg73r98:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (7949617195008) (.sub (.v 0) (.v 1))) (.mul (7949617195008) (.v 1))) (.mul (-7989530828800) (.v 2))) (.mul (1755529905344) (.v 3))) (.mul (4731632974656) (.sub (.v 4) (.v 5)))) (.mul (-6487162880000) (.v 6))) (.mul (-1209292358464) (.sub (.v 7) (.v 5)))) (.mul (6485400059548) (.v 8))) (.mul (118479183872) (.add (.v 9) (.mul (25) (.v 10))))) (.mul (731227157504) (.v 11))) (.mul (254223379962) (.v 12))) (.mul (61391894508) (.v 13))) (.mul (118147406092) (.v 14))) (.mul (86035009661) (.v 15))) (.k 0)
private noncomputable def fg73r99:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r100:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r101:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r102:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r103:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r104:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r105:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r106:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r107:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r108:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r109:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r110:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r111:FQ.R:=.le (.mul (0) (.k 1024)) (.v 15)
private noncomputable def fg73r112:FQ.R:=.le (.mul (0) (.k 1024)) (.v 14)
private noncomputable def fg73r113:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r114:FQ.R:=.le (.sub (.v 11) (.k 2)) (.v 10)
private noncomputable def fg73r115:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 11))) (.mul (4) (.v 5))))
private noncomputable def fg73r116:FQ.R:=.le (.neg (.k 1024)) (.v 12)
private noncomputable def fg73r117:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 13)
private noncomputable def fg73r118:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r119:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 15)
private noncomputable def fg73r120:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 1024)
private noncomputable def fg73r121:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 13)
private noncomputable def fg73r122:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 14)
private noncomputable def fg73r123:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 15)
private noncomputable def fg73r124:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r125:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r126:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r127:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r128:FQ.R:=.le (.mul (2) (.v 5)) (.v 11)
private noncomputable def fg73r129:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fg73r130:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def fg73r131:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r132:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def fg73r133:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r134:FQ.R:=.le (.add (.mul (-4) (.k 1024)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r135:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 1024))
private noncomputable def fg73r136:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 11))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r137:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def fg73r138:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 14)
private noncomputable def fg73r139:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def fg73r140:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r141:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r142:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def fg73r143:FQ.R:=.le (.v 11) (.k 0)
private noncomputable def fg73r144:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r145:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r146:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r147:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r148:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r149:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r150:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r151:FQ.R:=.le (.v 16) (.mul (2) (.v 4))
private noncomputable def fg73r152:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def fg73r153:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r154:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r155:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r156:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 13)
private noncomputable def fg73r157:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 1024))
private noncomputable def fg73r158:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (7949617195008) (.sub (.v 0) (.v 1))) (.mul (7949617195008) (.v 1))) (.mul (-7989530828800) (.v 2))) (.mul (1755529905344) (.v 3))) (.mul (4731632974656) (.sub (.v 4) (.v 5)))) (.mul (-6487162880000) (.v 6))) (.mul (-1209292358464) (.sub (.v 7) (.v 5)))) (.mul (6485400059548) (.v 8))) (.mul (118479183872) (.add (.v 9) (.mul (25) (.v 10))))) (.mul (731227157504) (.v 11))) (.mul (-2622445045616) (.v 12))) (.mul (254223379962) (.v 13))) (.mul (61391894508) (.v 14))) (.mul (118147406092) (.v 15))) (.mul (86035009661) (.v 16))) (.k 0)
private noncomputable def fg73r159:FQ.R:=.le (.sub (.mul (2) (.v 12)) (.v 0)) (.v 4)
private noncomputable def fg73r160:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r161:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r162:FQ.R:=.le (.neg (.k 1024)) (.v 13)
private noncomputable def fg73r163:FQ.R:=.le (.add (.mul (-12) (.k 1024)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r164:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r165:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 16)
private noncomputable def fg73r166:FQ.R:=.le (.k 1024) (.v 12)
private noncomputable def fg73r167:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r168:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r169:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 15)
private noncomputable def fg73r170:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 14)
private noncomputable def fg73r171:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r172:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def fg73r173:FQ.R:=.le (.sub (.v 12) (.k 1024)) (.v 8)
private noncomputable def fg73r174:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 1024))) (.v 14)
private noncomputable def fg73r175:FQ.R:=.le (.mul (2) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r176:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r177:FQ.R:=.le (.mul (4) (.k 1024)) (.v 16)
private noncomputable def fg73r178:FQ.R:=.le (.mul (6) (.k 1024)) (.v 15)
private noncomputable def fg73r179:FQ.R:=.le (.mul (4) (.k 1024)) (.v 13)
private noncomputable def fg73r180:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fg73r181:FQ.R:=.le (.mul (9) (.k 1024)) (.v 14)
private noncomputable def fg73r182:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r183:FQ.R:=.le (.k 1) (.add (.v 3) (.v 0))
private noncomputable def fg73r184:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def fg73r185:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r186:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fg73r187:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r188:FQ.R:=.le (.mul (2) (.add (.k 409) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r189:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 1024))
private noncomputable def fg73r190:FQ.R:=.le (.add (.k 820) (.k 1)) (.v 4)
private noncomputable def fg73r191:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r192:FQ.R:=.le (.add (.mul (2) (.v 12)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fg73r193:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fg73r194:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def fg73r195:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r196:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fg73r197:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 14)
private noncomputable def fg73r198:FQ.R:=.le (.mul (5) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r199:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r200:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r201:FQ.R:=.le (.v 17) (.k 1024)
private noncomputable def fg73r202:FQ.R:=.le (.mul (-5) (.k 1024)) (.v 14)
private noncomputable def fg73r203:FQ.R:=.le (.sub (.v 17) (.k 1024)) (.v 13)
private noncomputable def fg73r204:FQ.R:=.le (.mul (2) (.k 1024)) (.v 14)
private noncomputable def fg73r205:FQ.R:=.le (.v 17) (.mul (2) (.k 1024))
private noncomputable def fg73r206:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 16)
private noncomputable def fg73r207:FQ.R:=.le (.mul (2) (.k 1024)) (.v 13)
private noncomputable def fg73r208:FQ.R:=.le (.v 17) (.mul (3) (.k 1024))
private noncomputable def fg73r209:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 12)) (.k 1024))
private noncomputable def fg73r210:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r211:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def fg73r212:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 12)) (.v 17)) (.v 4))
private noncomputable def fg73r213:FQ.R:=.le (.mul (-9) (.k 1024)) (.v 14)
private noncomputable def fg73r214:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 460))
private noncomputable def fg73r215:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 1024))
private noncomputable def fg73r216:FQ.R:=.le (.mul (2) (.add (.k 460) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r217:FQ.R:=.le (.add (.k 613) (.k 1)) (.v 3)
private noncomputable def fg73r218:FQ.R:=.le (.add (.k 818) (.k 1)) (.v 4)
private noncomputable def fg73r219:FQ.R:=.eq (.v 12) (.k 1024)
private noncomputable def fg73r220:FQ.R:=.le (.v 17) (.k 1)
private noncomputable def fg73r221:FQ.R:=.le (.v 4) (.k 820)
private noncomputable def fg73r222:FQ.R:=.le (.k 2) (.v 17)
private noncomputable def fg73r223:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r224:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fg73r225:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def fg73r226:FQ.R:=.le (.mul (0) (.k 1024)) (.v 16)
private noncomputable def fg73r227:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 1024))
private noncomputable def fg73r228:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 11))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r229:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r230:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def fg73r231:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 15)
private noncomputable def fg73r232:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def fg73r233:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def fg73r234:FQ.R:=.le (.v 17) (.k 0)
private noncomputable def fg73r235:FQ.R:=.le (.v 3) (.k 853)
private noncomputable def fg73r236:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r237:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 17)
private noncomputable def fg73r238:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def fg73r239:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def fg73r240:FQ.R:=.le (.v 9) (.k 3394)
private noncomputable def fg73r241:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 3)
private noncomputable def fg73r242:FQ.R:=.le (.add (.k 3394) (.k 1)) (.v 9)
private noncomputable def fg73r243:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r244:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r245:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fg73r246:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 14)
private noncomputable def fg73r247:FQ.R:=.le (.mul (8) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r248:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r249:FQ.R:=.eq (.v 8) (.v 12)
private noncomputable def fg73r250:FQ.R:=.eq (.v 12) (.mul (2) (.k 1024))
private noncomputable def fg73r251:FQ.R:=.le (.mul (2) (.v 12)) (.mul (3) (.v 8))
private noncomputable def fg73r252:FQ.R:=.eq (.v 12) (.mul (3) (.k 1024))
private noncomputable def fg73r253:FQ.R:=.le (.mul (4) (.k 1024)) (.v 8)
private noncomputable def fg73r254:FQ.R:=.le (.mul (4) (.k 1024)) (.v 12)
private noncomputable def fg73r255:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r256:FQ.R:=.le (.v 18) (.k 1024)
private noncomputable def fg73r257:FQ.R:=.le (.sub (.v 18) (.k 1024)) (.v 13)
private noncomputable def fg73r258:FQ.R:=.le (.v 18) (.mul (2) (.k 1024))
private noncomputable def fg73r259:FQ.R:=.le (.v 18) (.mul (3) (.k 1024))
private noncomputable def fg73r260:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r261:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def fg73r262:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 18))) (.v 14)
private noncomputable def fg73r263:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fg73r264:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (0) (.v 19))) (.v 16)
private noncomputable def fg73r265:FQ.R:=.le (.mul (2) (.k 1024)) (.v 12)
private noncomputable def fg73r266:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def fg73r267:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 19))) (.v 14)
private noncomputable def fg73r268:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r269:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (0) (.v 20))) (.v 16)
private noncomputable def fg73r270:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r271:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 17))) (.v 14)
private noncomputable def fg73r272:FQ.R:=.le (.sub (.v 19) (.k 1024)) (.v 13)
private noncomputable def fg73r273:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (2) (.v 19))) (.v 15)
private noncomputable def fg73r274:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 18)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r0,fg73r2,fg73r3],[1,1,1]⟩,⟨[fg73r4,fg73r5,fg73r2],[1,1,1]⟩,⟨[fg73r6,fg73r7,fg73r8],[1,1,1]⟩,⟨[fg73r3,fg73r0,fg73r9],[1,1,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r10,fg73r11],[1,1]⟩,⟨[fg73r12,fg73r13],[1,1]⟩,⟨[fg73r14,fg73r15],[-1,1]⟩,⟨[fg73r16,fg73r17],[1,-1]⟩,⟨[fg73r16,fg73r18],[1,1]⟩,⟨[fg73r19,fg73r16],[-1,1]⟩,⟨[fg73r19,fg73r17],[1,-1]⟩,⟨[fg73r19,fg73r18],[1,1]⟩,⟨[fg73r16,fg73r20],[1,1]⟩,⟨[fg73r21,fg73r20],[1,1]⟩,⟨[fg73r16,fg73r22],[1,1]⟩,⟨[fg73r21,fg73r22],[1,1]⟩,⟨[fg73r17,fg73r22],[1,1]⟩,⟨[fg73r16,fg73r23],[1,1]⟩,⟨[fg73r21,fg73r23],[1,1]⟩,⟨[fg73r17,fg73r23],[1,1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r24,fg73r25,fg73r26,fg73r27,fg73r28,fg73r29],[2,-6,10,12,-6,1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 5 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r30,fg73r31,fg73r32,fg73r33,fg73r34,fg73r35,fg73r36],[4,4,12,4,12,28,-1]⟩,⟨[fg73r35,fg73r34,fg73r31,fg73r37,fg73r27,fg73r38,fg73r39],[3,3,3,1,4,5,6]⟩,⟨[fg73r35,fg73r40,fg73r41,fg73r42,fg73r43,fg73r44],[1,1,1,2,-3,1]⟩]
private theorem fg73k4:WidePrice73.allOkay73 6 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r30,fg73r45,fg73r46,fg73r47,fg73r34,fg73r31,fg73r48,fg73r35,fg73r49],[2,4,1,1,43,2,1,51,-1]⟩,⟨[fg73r50,fg73r51,fg73r52,fg73r53,fg73r46,fg73r54,fg73r55,fg73r56,fg73r57],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r35,fg73r58,fg73r59,fg73r60,fg73r46,fg73r61,fg73r62,fg73r63,fg73r64],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r35,fg73r65,fg73r66,fg73r67,fg73r55,fg73r68,fg73r57,fg73r69,fg73r70],[2,-6,8,6,6,2,12,10,1]⟩,⟨[fg73r71,fg73r52,fg73r66,fg73r31,fg73r72,fg73r73,fg73r74,fg73r75,fg73r76],[-6,14,2,6,6,10,12,2,1]⟩,⟨[fg73r30,fg73r34,fg73r77,fg73r35,fg73r31,fg73r78,fg73r79,fg73r80,fg73r81],[2,6,6,14,2,12,-6,10,1]⟩,⟨[fg73r82,fg73r83,fg73r84,fg73r85,fg73r86,fg73r87,fg73r88,fg73r89],[4,6,8,14,6,12,12,-3]⟩]
private theorem fg73k5:WidePrice73.allOkay73 8 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r90,fg73r91,fg73r83,fg73r92,fg73r93,fg73r94,fg73r95,fg73r96,fg73r42,fg73r97],[8,412,168,23,164,16,152,8,336,76]⟩]
private theorem fg73k6:WidePrice73.allOkay73 9 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r98,fg73r99,fg73r100,fg73r101,fg73r102,fg73r103,fg73r35,fg73r104,fg73r105,fg73r31,fg73r106,fg73r107,fg73r108,fg73r109,fg73r110],[1,-1755529905344,1761170308096,2964822263808,1761170308096,6485400059548,4984794931200,118479183872,731227157504,1462454315008,254223379962,61391894508,118147406092,86035009661,2961979596800]⟩,⟨[fg73r98,fg73r99,fg73r100,fg73r101,fg73r102,fg73r103,fg73r35,fg73r104,fg73r105,fg73r31,fg73r106,fg73r107,fg73r108,fg73r111,fg73r110],[1,-1755529905344,1761170308096,2964822263808,1761170308096,6485400059548,4984794931200,118479183872,731227157504,1462454315008,254223379962,61391894508,118147406092,86035009661,2961979596800]⟩,⟨[fg73r98,fg73r99,fg73r100,fg73r101,fg73r102,fg73r103,fg73r35,fg73r104,fg73r105,fg73r31,fg73r106,fg73r107,fg73r112,fg73r109,fg73r110],[1,-1755529905344,1761170308096,2964822263808,1761170308096,6485400059548,4984794931200,118479183872,731227157504,1462454315008,254223379962,61391894508,118147406092,86035009661,2961979596800]⟩,⟨[fg73r98,fg73r99,fg73r100,fg73r101,fg73r102,fg73r103,fg73r35,fg73r104,fg73r105,fg73r31,fg73r106,fg73r107,fg73r112,fg73r111,fg73r110],[1,-1755529905344,1761170308096,2964822263808,1761170308096,6485400059548,4984794931200,118479183872,731227157504,1462454315008,254223379962,61391894508,118147406092,86035009661,2961979596800]⟩,⟨[fg73r98,fg73r113,fg73r102,fg73r103,fg73r31,fg73r101,fg73r38,fg73r114,fg73r115,fg73r116,fg73r117,fg73r112,fg73r118,fg73r119,fg73r110,fg73r120],[3,10518639738880,3458270816256,19456200178644,4435745054720,5484578084864,5072230422528,649818940416,118479183872,762670139886,184175683524,354442218276,10518639738880,258105028983,8236119849984,-2501439267728]⟩,⟨[fg73r98,fg73r113,fg73r102,fg73r103,fg73r31,fg73r101,fg73r38,fg73r114,fg73r115,fg73r116,fg73r117,fg73r112,fg73r118,fg73r111,fg73r110,fg73r120],[3,10518639738880,3458270816256,19456200178644,4435745054720,5484578084864,5072230422528,649818940416,118479183872,762670139886,184175683524,354442218276,10518639738880,258105028983,8236119849984,-2501439267728]⟩,⟨[fg73r98,fg73r115,fg73r113,fg73r102,fg73r103,fg73r31,fg73r101,fg73r38,fg73r114,fg73r116,fg73r121,fg73r122,fg73r118,fg73r123,fg73r110,fg73r124],[3,118479183872,10518639738880,3458270816256,19456200178644,4435745054720,5484578084864,5072230422528,649818940416,762670139886,184175683524,354442218276,10518639738880,258105028983,8236119849984,2501439267728]⟩,⟨[fg73r98,fg73r125,fg73r118,fg73r126,fg73r103,fg73r35,fg73r127,fg73r104,fg73r128,fg73r116,fg73r129,fg73r130,fg73r131,fg73r123,fg73r110,fg73r132],[1,307503976448,6179658903552,3522340616192,6485400059548,7642113218560,2059886301184,118479183872,731227157504,254223379962,61391894508,118147406092,904935962624,86035009661,2961979596800,998732560140]⟩,⟨[fg73r98,fg73r118,fg73r126,fg73r103,fg73r35,fg73r127,fg73r104,fg73r128,fg73r125,fg73r116,fg73r129,fg73r130,fg73r131,fg73r111,fg73r110,fg73r132],[1,6179658903552,3522340616192,6485400059548,7642113218560,2059886301184,118479183872,731227157504,307503976448,254223379962,61391894508,118147406092,904935962624,86035009661,2961979596800,998732560140]⟩,⟨[fg73r98,fg73r118,fg73r126,fg73r103,fg73r35,fg73r127,fg73r104,fg73r128,fg73r125,fg73r116,fg73r129,fg73r112,fg73r131,fg73r123,fg73r110,fg73r132],[1,6179658903552,3522340616192,6485400059548,7642113218560,2059886301184,118479183872,731227157504,307503976448,254223379962,61391894508,118147406092,904935962624,86035009661,2961979596800,998732560140]⟩,⟨[fg73r98,fg73r118,fg73r126,fg73r103,fg73r35,fg73r127,fg73r104,fg73r128,fg73r125,fg73r116,fg73r129,fg73r112,fg73r131,fg73r111,fg73r110,fg73r132],[1,6179658903552,3522340616192,6485400059548,7642113218560,2059886301184,118479183872,731227157504,307503976448,254223379962,61391894508,118147406092,904935962624,86035009661,2961979596800,998732560140]⟩,⟨[fg73r98,fg73r125,fg73r118,fg73r126,fg73r103,fg73r35,fg73r127,fg73r104,fg73r128,fg73r116,fg73r129,fg73r133,fg73r131,fg73r134,fg73r110,fg73r135],[1,307503976448,6179658903552,3522340616192,6485400059548,7642113218560,2059886301184,118479183872,731227157504,254223379962,61391894508,118147406092,904935962624,86035009661,2961979596800,880585154048]⟩]
private theorem fg73k7:WidePrice73.allOkay73 16 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r98,fg73r136,fg73r113,fg73r118,fg73r137,fg73r52,fg73r103,fg73r101,fg73r31,fg73r114,fg73r102,fg73r116,fg73r117,fg73r138,fg73r119,fg73r139,fg73r120],[1,118479183872,6286744986624,2123956101120,592395919360,1168774388736,6485400059548,2602036470784,1676046991360,2961979596800,1168774388736,254223379962,61391894508,118147406092,86035009661,1560581444608,-1623674315056]⟩,⟨[fg73r98,fg73r115,fg73r140,fg73r118,fg73r102,fg73r141,fg73r103,fg73r142,fg73r143,fg73r128,fg73r116,fg73r117,fg73r138,fg73r35,fg73r119,fg73r110,fg73r120],[3,118479183872,16003217823744,16003217823744,3458270816256,1048833030144,19456200178644,16003217823744,3185934151680,2536115211264,762670139886,184175683524,354442218276,6533411115008,258105028983,8885938790400,-6502243723664]⟩,⟨[fg73r98,fg73r144,fg73r101,fg73r31,fg73r35,fg73r103,fg73r113,fg73r52,fg73r143,fg73r128,fg73r116,fg73r117,fg73r138,fg73r140,fg73r119,fg73r110,fg73r120],[1,59239591936,6190964920320,3207607173120,719544311808,6485400059548,328232859648,1152756938752,1029943150592,1761170308096,254223379962,61391894508,118147406092,592395919360,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r52,fg73r101,fg73r46,fg73r143,fg73r103,fg73r35,fg73r145,fg73r31,fg73r128,fg73r116,fg73r117,fg73r138,fg73r140,fg73r119,fg73r110,fg73r120],[1,1152756938752,6519197779968,2994014496768,1029943150592,6485400059548,719544311808,59239591936,3864072892416,1761170308096,254223379962,61391894508,118147406092,592395919360,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r140,fg73r146,fg73r100,fg73r101,fg73r35,fg73r103,fg73r143,fg73r31,fg73r128,fg73r116,fg73r117,fg73r138,fg73r52,fg73r119,fg73r110,fg73r120],[1,592395919360,59239591936,560361019392,4149614102528,719544311808,6485400059548,1029943150592,309697376256,1761170308096,254223379962,61391894508,118147406092,1777187758080,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r147,fg73r148,fg73r101,fg73r35,fg73r103,fg73r31,fg73r46,fg73r102,fg73r128,fg73r116,fg73r117,fg73r138,fg73r52,fg73r119,fg73r110,fg73r120],[1,29619795968,29619795968,4149614102528,1311940231168,6485400059548,2369583677440,321483151360,1029943150592,731227157504,254223379962,61391894508,118147406092,1900001546240,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r149,fg73r101,fg73r100,fg73r35,fg73r103,fg73r143,fg73r140,fg73r31,fg73r128,fg73r116,fg73r117,fg73r138,fg73r52,fg73r119,fg73r110,fg73r120],[3,29619795968,12448842307584,1088687138816,2158632935424,19456200178644,3089829451776,1184791838720,929092128768,5283510924288,762670139886,184175683524,354442218276,5923959193600,258105028983,8885938790400,-3093835187088]⟩,⟨[fg73r98,fg73r150,fg73r101,fg73r35,fg73r140,fg73r46,fg73r103,fg73r143,fg73r31,fg73r128,fg73r116,fg73r117,fg73r138,fg73r52,fg73r119,fg73r110,fg73r120],[3,14809897984,13633634146304,2158632935424,592395919360,96104699904,19456200178644,3089829451776,3298675806208,5283510924288,762670139886,184175683524,354442218276,7012646332416,258105028983,8885938790400,-3093835187088]⟩,⟨[fg73r98,fg73r52,fg73r35,fg73r46,fg73r31,fg73r143,fg73r103,fg73r151,fg73r145,fg73r128,fg73r116,fg73r117,fg73r138,fg73r101,fg73r119,fg73r110,fg73r120],[1,1152756938752,1311940231168,2994014496768,3864072892416,1029943150592,6485400059548,592395919360,59239591936,1761170308096,254223379962,61391894508,118147406092,6519197779968,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r151,fg73r146,fg73r31,fg73r35,fg73r52,fg73r103,fg73r46,fg73r102,fg73r128,fg73r116,fg73r117,fg73r138,fg73r101,fg73r119,fg73r110,fg73r120],[1,592395919360,59239591936,2369583677440,1311940231168,1307605626880,6485400059548,469582131200,1029943150592,731227157504,254223379962,61391894508,118147406092,4149614102528,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r147,fg73r148,fg73r35,fg73r31,fg73r52,fg73r103,fg73r102,fg73r46,fg73r128,fg73r116,fg73r117,fg73r138,fg73r101,fg73r119,fg73r110,fg73r120],[1,29619795968,29619795968,1311940231168,2369583677440,1900001546240,6485400059548,1029943150592,321483151360,731227157504,254223379962,61391894508,118147406092,4149614102528,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r149,fg73r35,fg73r31,fg73r52,fg73r103,fg73r46,fg73r151,fg73r102,fg73r128,fg73r116,fg73r117,fg73r138,fg73r101,fg73r119,fg73r110,fg73r120],[3,29619795968,3343424774144,7108751032320,3922816880640,19456200178644,2001142312960,1184791838720,3089829451776,2193681472512,762670139886,184175683524,354442218276,12448842307584,258105028983,8885938790400,-3093835187088]⟩,⟨[fg73r98,fg73r150,fg73r151,fg73r35,fg73r31,fg73r152,fg73r103,fg73r143,fg73r52,fg73r128,fg73r116,fg73r117,fg73r138,fg73r101,fg73r119,fg73r110,fg73r120],[3,14809897984,688500619264,2847133554688,3106466406400,48052349952,19456200178644,3089829451776,6964593982464,5283510924288,762670139886,184175683524,354442218276,13537529446400,258105028983,8885938790400,-3093835187088]⟩,⟨[fg73r98,fg73r153,fg73r143,fg73r35,fg73r100,fg73r101,fg73r103,fg73r152,fg73r31,fg73r128,fg73r116,fg73r117,fg73r138,fg73r119,fg73r110,fg73r120],[1,59239591936,1029943150592,719544311808,1448954898432,4742010021888,6485400059548,888593879040,1494489214976,1761170308096,254223379962,61391894508,118147406092,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r140,fg73r35,fg73r31,fg73r52,fg73r103,fg73r145,fg73r101,fg73r143,fg73r128,fg73r116,fg73r117,fg73r138,fg73r46,fg73r119,fg73r110,fg73r120],[1,592395919360,719544311808,3864072892416,1152756938752,6485400059548,59239591936,6519197779968,1029943150592,1761170308096,254223379962,61391894508,118147406092,2994014496768,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r140,fg73r146,fg73r101,fg73r35,fg73r46,fg73r103,fg73r52,fg73r102,fg73r105,fg73r31,fg73r116,fg73r117,fg73r138,fg73r119,fg73r110,fg73r120],[1,592395919360,59239591936,4149614102528,719544311808,1200809288704,6485400059548,576378469376,1761170308096,731227157504,3832037992448,254223379962,61391894508,118147406092,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r154,fg73r148,fg73r31,fg73r52,fg73r103,fg73r101,fg73r35,fg73r113,fg73r143,fg73r128,fg73r116,fg73r117,fg73r138,fg73r119,fg73r110,fg73r120],[11,177718775808,473916735488,5663882936320,25713036552192,71339400655028,46774361026560,9692175187968,3610561456128,11329374656512,19372873389056,2796457179582,675310839588,1299621467012,946385106271,32581775564800,-11344062352656]⟩,⟨[fg73r98,fg73r149,fg73r31,fg73r35,fg73r52,fg73r103,fg73r101,fg73r140,fg73r100,fg73r143,fg73r128,fg73r116,fg73r117,fg73r138,fg73r119,fg73r110,fg73r120],[3,29619795968,929092128768,2158632935424,5923959193600,19456200178644,12448842307584,1184791838720,1088687138816,3089829451776,5283510924288,762670139886,184175683524,354442218276,258105028983,8885938790400,-3093835187088]⟩,⟨[fg73r98,fg73r150,fg73r140,fg73r52,fg73r31,fg73r103,fg73r101,fg73r35,fg73r113,fg73r143,fg73r128,fg73r116,fg73r117,fg73r138,fg73r119,fg73r110,fg73r120],[3,14809897984,592395919360,7012646332416,3106466406400,19456200178644,13537529446400,2158632935424,96104699904,3089829451776,5283510924288,762670139886,184175683524,354442218276,258105028983,8885938790400,-3093835187088]⟩,⟨[fg73r98,fg73r140,fg73r145,fg73r46,fg73r52,fg73r103,fg73r143,fg73r35,fg73r31,fg73r128,fg73r116,fg73r117,fg73r138,fg73r101,fg73r119,fg73r110,fg73r120],[1,592395919360,59239591936,2994014496768,1152756938752,6485400059548,1029943150592,719544311808,3864072892416,1761170308096,254223379962,61391894508,118147406092,6519197779968,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r140,fg73r146,fg73r46,fg73r52,fg73r103,fg73r102,fg73r101,fg73r35,fg73r105,fg73r31,fg73r116,fg73r117,fg73r138,fg73r119,fg73r110,fg73r120],[1,592395919360,59239591936,1200809288704,576378469376,6485400059548,1761170308096,4149614102528,719544311808,731227157504,3832037992448,254223379962,61391894508,118147406092,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r155,fg73r148,fg73r113,fg73r52,fg73r103,fg73r101,fg73r35,fg73r143,fg73r128,fg73r116,fg73r117,fg73r138,fg73r31,fg73r119,fg73r110,fg73r120],[5,88859387904,207338571776,2085461237760,11687743887360,32427000297740,21624588871680,3597721559040,5149715752960,8805851540480,1271116899810,306959472540,590737030460,3301523599360,430175048305,14809897984000,-5156391978480]⟩,⟨[fg73r98,fg73r149,fg73r35,fg73r100,fg73r52,fg73r103,fg73r101,fg73r140,fg73r143,fg73r128,fg73r116,fg73r117,fg73r138,fg73r31,fg73r119,fg73r110,fg73r120],[3,29619795968,2158632935424,1088687138816,5923959193600,19456200178644,12448842307584,1184791838720,3089829451776,5283510924288,762670139886,184175683524,354442218276,929092128768,258105028983,8885938790400,-3093835187088]⟩,⟨[fg73r98,fg73r150,fg73r113,fg73r140,fg73r52,fg73r103,fg73r101,fg73r35,fg73r143,fg73r128,fg73r116,fg73r117,fg73r138,fg73r31,fg73r119,fg73r110,fg73r120],[3,14809897984,96104699904,592395919360,7012646332416,19456200178644,13537529446400,2158632935424,3089829451776,5283510924288,762670139886,184175683524,354442218276,3106466406400,258105028983,8885938790400,-3093835187088]⟩,⟨[fg73r98,fg73r113,fg73r118,fg73r137,fg73r52,fg73r103,fg73r101,fg73r31,fg73r114,fg73r102,fg73r136,fg73r116,fg73r117,fg73r138,fg73r111,fg73r139,fg73r120],[1,6286744986624,2123956101120,592395919360,1168774388736,6485400059548,2602036470784,1676046991360,2961979596800,1168774388736,118479183872,254223379962,61391894508,118147406092,86035009661,1560581444608,-1623674315056]⟩,⟨[fg73r98,fg73r140,fg73r118,fg73r102,fg73r141,fg73r103,fg73r142,fg73r143,fg73r128,fg73r115,fg73r116,fg73r117,fg73r138,fg73r35,fg73r111,fg73r110,fg73r120],[3,16003217823744,16003217823744,3458270816256,1048833030144,19456200178644,16003217823744,3185934151680,2536115211264,118479183872,762670139886,184175683524,354442218276,6533411115008,258105028983,8885938790400,-6502243723664]⟩,⟨[fg73r98,fg73r101,fg73r31,fg73r35,fg73r103,fg73r113,fg73r52,fg73r143,fg73r128,fg73r144,fg73r116,fg73r117,fg73r138,fg73r140,fg73r111,fg73r110,fg73r120],[1,6190964920320,3207607173120,719544311808,6485400059548,328232859648,1152756938752,1029943150592,1761170308096,59239591936,254223379962,61391894508,118147406092,592395919360,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r102,fg73r31,fg73r101,fg73r103,fg73r35,fg73r125,fg73r105,fg73r66,fg73r147,fg73r116,fg73r117,fg73r138,fg73r140,fg73r111,fg73r110,fg73r120],[1,3522340616192,2615211253760,1780030425088,6485400059548,1904336150528,888593879040,731227157504,3522340616192,59239591936,254223379962,61391894508,118147406092,1777187758080,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r143,fg73r35,fg73r100,fg73r101,fg73r103,fg73r152,fg73r31,fg73r128,fg73r153,fg73r116,fg73r117,fg73r138,fg73r111,fg73r110,fg73r120],[1,1029943150592,719544311808,1448954898432,4742010021888,6485400059548,888593879040,1494489214976,1761170308096,59239591936,254223379962,61391894508,118147406092,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r115,fg73r118,fg73r102,fg73r66,fg73r103,fg73r140,fg73r105,fg73r100,fg73r154,fg73r116,fg73r117,fg73r138,fg73r35,fg73r111,fg73r110,fg73r120],[25,98258875392,100020111398400,49859079660800,10480537412096,162135001488700,106688118824960,15922465928192,5631873514240,1333601485312,6355584499050,1534797362700,2953685152300,120831034379776,2150875241525,74049489920000,-25290665515440]⟩,⟨[fg73r98,fg73r101,fg73r118,fg73r102,fg73r125,fg73r103,fg73r140,fg73r105,fg73r66,fg73r155,fg73r116,fg73r117,fg73r138,fg73r35,fg73r111,fg73r110,fg73r120],[1,595238586368,2123956101120,2337548777472,1134221455360,6485400059548,4146771435520,731227157504,1152756938752,59239591936,254223379962,61391894508,118147406092,2843500412928,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r136,fg73r113,fg73r118,fg73r137,fg73r52,fg73r103,fg73r101,fg73r31,fg73r114,fg73r102,fg73r116,fg73r156,fg73r122,fg73r123,fg73r139,fg73r157],[1,118479183872,6286744986624,2123956101120,592395919360,1168774388736,6485400059548,2602036470784,1676046991360,2961979596800,1168774388736,254223379962,61391894508,118147406092,86035009661,1560581444608,-1623674315056]⟩]
private theorem fg73k8:WidePrice73.allOkay73 17 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r98,fg73r115,fg73r140,fg73r118,fg73r102,fg73r141,fg73r103,fg73r142,fg73r143,fg73r128,fg73r116,fg73r156,fg73r122,fg73r35,fg73r123,fg73r110,fg73r157],[3,118479183872,16003217823744,16003217823744,3458270816256,1048833030144,19456200178644,16003217823744,3185934151680,2536115211264,762670139886,184175683524,354442218276,6533411115008,258105028983,8885938790400,-6502243723664]⟩,⟨[fg73r98,fg73r144,fg73r101,fg73r31,fg73r35,fg73r103,fg73r113,fg73r52,fg73r143,fg73r128,fg73r116,fg73r156,fg73r122,fg73r140,fg73r123,fg73r110,fg73r157],[1,59239591936,6190964920320,3207607173120,719544311808,6485400059548,328232859648,1152756938752,1029943150592,1761170308096,254223379962,61391894508,118147406092,592395919360,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r147,fg73r102,fg73r31,fg73r101,fg73r103,fg73r35,fg73r125,fg73r105,fg73r66,fg73r116,fg73r156,fg73r122,fg73r140,fg73r123,fg73r110,fg73r157],[1,59239591936,3522340616192,2615211253760,1780030425088,6485400059548,1904336150528,888593879040,731227157504,3522340616192,254223379962,61391894508,118147406092,1777187758080,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r153,fg73r143,fg73r35,fg73r100,fg73r101,fg73r103,fg73r152,fg73r31,fg73r128,fg73r116,fg73r156,fg73r122,fg73r123,fg73r110,fg73r157],[1,59239591936,1029943150592,719544311808,1448954898432,4742010021888,6485400059548,888593879040,1494489214976,1761170308096,254223379962,61391894508,118147406092,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r98,fg73r154,fg73r115,fg73r118,fg73r102,fg73r66,fg73r103,fg73r140,fg73r105,fg73r100,fg73r116,fg73r156,fg73r122,fg73r35,fg73r123,fg73r110,fg73r157],[25,1333601485312,98258875392,100020111398400,49859079660800,10480537412096,162135001488700,106688118824960,15922465928192,5631873514240,6355584499050,1534797362700,2953685152300,120831034379776,2150875241525,74049489920000,-25290665515440]⟩,⟨[fg73r98,fg73r155,fg73r101,fg73r118,fg73r102,fg73r125,fg73r103,fg73r140,fg73r105,fg73r66,fg73r116,fg73r156,fg73r122,fg73r35,fg73r123,fg73r110,fg73r157],[1,59239591936,595238586368,2123956101120,2337548777472,1134221455360,6485400059548,4146771435520,731227157504,1152756938752,254223379962,61391894508,118147406092,2843500412928,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r158,fg73r35,fg73r159,fg73r125,fg73r160,fg73r103,fg73r141,fg73r104,fg73r161,fg73r128,fg73r162,fg73r163,fg73r164,fg73r165,fg73r110,fg73r166],[1,7392098842624,3522340616192,6487162880000,2964822263808,6485400059548,5929644527616,118479183872,2059886301184,731227157504,254223379962,61391894508,118147406092,86035009661,2961979596800,4422236186768]⟩,⟨[fg73r158,fg73r167,fg73r168,fg73r125,fg73r35,fg73r141,fg73r103,fg73r58,fg73r159,fg73r104,fg73r161,fg73r128,fg73r162,fg73r163,fg73r169,fg73r165,fg73r110,fg73r166],[1,988274087936,128921115892,6487162880000,2450728402944,1976548175872,6485400059548,988274087936,4510614704128,118479183872,2059886301184,731227157504,254223379962,61391894508,118147406092,86035009661,2961979596800,6398784362640]⟩,⟨[fg73r158,fg73r167,fg73r120,fg73r141,fg73r35,fg73r103,fg73r58,fg73r125,fg73r159,fg73r104,fg73r161,fg73r128,fg73r162,fg73r170,fg73r169,fg73r165,fg73r110,fg73r166],[1,988274087936,55254567632,1976548175872,2450728402944,6485400059548,988274087936,6487162880000,4510614704128,118479183872,2059886301184,731227157504,254223379962,61391894508,118147406092,86035009661,2961979596800,6398784362640]⟩,⟨[fg73r158,fg73r104,fg73r167,fg73r171,fg73r125,fg73r172,fg73r103,fg73r58,fg73r173,fg73r35,fg73r161,fg73r128,fg73r107,fg73r174,fg73r169,fg73r165,fg73r110,fg73r175],[1,118479183872,988274087936,1976548175872,3953096351744,4510614704128,3862955013932,988274087936,2622445045616,6961343107072,2059886301184,731227157504,254223379962,61391894508,118147406092,86035009661,2961979596800,128921115892]⟩,⟨[fg73r158,fg73r100,fg73r31,fg73r176,fg73r103,fg73r58,fg73r167,fg73r83,fg73r104,fg73r128,fg73r177,fg73r173,fg73r178,fg73r179,fg73r180,fg73r1,fg73r110,fg73r181],[1,6487162880000,3869758226432,-1755529905344,3862955013932,2964822263808,2964822263808,2059886301184,118479183872,731227157504,86035009661,2622445045616,118147406092,254223379962,5929644527616,944849596416,2961979596800,61391894508]⟩,⟨[fg73r158,fg73r167,fg73r100,fg73r83,fg73r171,fg73r103,fg73r58,fg73r176,fg73r104,fg73r128,fg73r177,fg73r173,fg73r178,fg73r179,fg73r182,fg73r125,fg73r110,fg73r181],[1,988274087936,4510614704128,2059886301184,4036434477056,3862955013932,988274087936,221018270528,118479183872,731227157504,86035009661,2622445045616,118147406092,254223379962,9021229408256,6012982652928,2961979596800,61391894508]⟩,⟨[fg73r158,fg73r38,fg73r183,fg73r139,fg73r103,fg73r125,fg73r171,fg73r104,fg73r184,fg73r180,fg73r177,fg73r173,fg73r178,fg73r179,fg73r176,fg73r110,fg73r181],[1,3522340616192,12416807407616,731227157504,3862955013932,14476693708800,7989530828800,118479183872,3522340616192,9451985143808,86035009661,2622445045616,118147406092,254223379962,1209292358464,2961979596800,61391894508]⟩,⟨[fg73r158,fg73r176,fg73r100,fg73r93,fg73r103,fg73r35,fg73r104,fg73r185,fg73r128,fg73r177,fg73r173,fg73r178,fg73r179,fg73r186,fg73r125,fg73r110,fg73r181],[1,1209292358464,1462454315008,7989530828800,3862955013932,5889730893824,118479183872,2059886301184,731227157504,86035009661,2622445045616,118147406092,254223379962,2964822263808,2964822263808,2961979596800,61391894508]⟩,⟨[fg73r158,fg73r187,fg73r171,fg73r35,fg73r103,fg73r58,fg73r167,fg73r104,fg73r161,fg73r128,fg73r177,fg73r173,fg73r178,fg73r179,fg73r176,fg73r125,fg73r110,fg73r181],[1,4510614704128,1976548175872,6961343107072,3862955013932,988274087936,988274087936,118479183872,2059886301184,731227157504,86035009661,2622445045616,118147406092,254223379962,221018270528,3953096351744,2961979596800,61391894508]⟩,⟨[fg73r158,fg73r167,fg73r58,fg73r173,fg73r103,fg73r188,fg73r125,fg73r35,fg73r104,fg73r83,fg73r114,fg73r107,fg73r138,fg73r119,fg73r139,fg73r165,fg73r93,fg73r189],[1,988274087936,988274087936,2622445045616,3862955013932,4510614704128,1976548175872,4984794931200,118479183872,3522340616192,2961979596800,254223379962,61391894508,118147406092,3693206754304,86035009661,4036434477056,55254567632]⟩,⟨[fg73r158,fg73r128,fg73r35,fg73r125,fg73r190,fg73r189,fg73r103,fg73r58,fg73r173,fg73r104,fg73r167,fg73r107,fg73r138,fg73r119,fg73r83,fg73r165,fg73r110,fg73r93],[1,731227157504,4984794931200,6487162880000,4510614704128,55254567632,3862955013932,988274087936,2622445045616,118479183872,988274087936,254223379962,61391894508,118147406092,2059886301184,86035009661,2961979596800,4036434477056]⟩]
private theorem fg73k9:WidePrice73.allOkay73 17 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r158,fg73r191,fg73r192,fg73r125,fg73r167,fg73r193,fg73r103,fg73r58,fg73r35,fg73r194,fg73r104,fg73r105,fg73r31,fg73r162,fg73r163,fg73r164,fg73r165,fg73r110,fg73r166],[15,3059894226432,40595532337152,97307443200000,28355955431424,22983829256192,97281000893220,28355955431424,34176391630848,17611703080960,1777187758080,10968407362560,11192562374656,3813350699430,920878417620,1772211091380,1290525144915,44429693952000,41854388990064]⟩,⟨[fg73r158,fg73r167,fg73r191,fg73r125,fg73r31,fg73r35,fg73r103,fg73r58,fg73r194,fg73r192,fg73r104,fg73r105,fg73r66,fg73r162,fg73r163,fg73r169,fg73r165,fg73r110,fg73r166],[5,9451985143808,1610701772604,32435814400000,11392130543616,11392130543616,32427000297740,9451985143808,13531844112384,13531844112384,592395919360,3656135787520,22983829256192,1271116899810,306959472540,590737030460,430175048305,14809897984000,13951462996688]⟩,⟨[fg73r158,fg73r167,fg73r120,fg73r125,fg73r31,fg73r35,fg73r103,fg73r58,fg73r194,fg73r192,fg73r104,fg73r105,fg73r66,fg73r162,fg73r170,fg73r169,fg73r165,fg73r110,fg73r166],[5,9451985143808,2531580190224,32435814400000,11392130543616,11392130543616,32427000297740,9451985143808,13531844112384,13531844112384,592395919360,3656135787520,22983829256192,1271116899810,306959472540,590737030460,430175048305,14809897984000,13951462996688]⟩,⟨[fg73r158,fg73r195,fg73r196,fg73r171,fg73r125,fg73r172,fg73r103,fg73r194,fg73r173,fg73r35,fg73r161,fg73r128,fg73r162,fg73r174,fg73r169,fg73r165,fg73r110,fg73r124],[1,4386572470272,118479183872,6166602895360,9486862710784,3048423880704,3862955013932,118479183872,2622445045616,10443365390336,1704448749568,731227157504,254223379962,61391894508,118147406092,86035009661,2961979596800,860016527604]⟩,⟨[fg73r158,fg73r195,fg73r196,fg73r171,fg73r194,fg73r125,fg73r172,fg73r103,fg73r128,fg73r173,fg73r161,fg73r35,fg73r162,fg73r197,fg73r169,fg73r165,fg73r110,fg73r198],[1,4386572470272,118479183872,6166602895360,118479183872,9486862710784,3048423880704,3862955013932,731227157504,2622445045616,1704448749568,10443365390336,254223379962,61391894508,118147406092,86035009661,2961979596800,675840844080]⟩,⟨[fg73r158,fg73r195,fg73r196,fg73r171,fg73r194,fg73r125,fg73r172,fg73r103,fg73r161,fg73r173,fg73r35,fg73r128,fg73r162,fg73r170,fg73r169,fg73r165,fg73r110,fg73r199],[1,4386572470272,118479183872,6166602895360,118479183872,9486862710784,3048423880704,3862955013932,1704448749568,2622445045616,10443365390336,731227157504,254223379962,61391894508,118147406092,86035009661,2961979596800,675840844080]⟩,⟨[fg73r158,fg73r167,fg73r176,fg73r141,fg73r35,fg73r200,fg73r103,fg73r58,fg73r125,fg73r104,fg73r161,fg73r128,fg73r201,fg73r202,fg73r123,fg73r165,fg73r203,fg73r110,fg73r166],[1,988274087936,221018270528,1976548175872,2450728402944,2255307352064,6485400059548,988274087936,6487162880000,118479183872,2059886301184,731227157504,2001083972102,61391894508,118147406092,86035009661,254223379962,2961979596800,6398784362640]⟩,⟨[fg73r158,fg73r167,fg73r176,fg73r141,fg73r35,fg73r200,fg73r103,fg73r58,fg73r125,fg73r104,fg73r161,fg73r128,fg73r204,fg73r205,fg73r166,fg73r111,fg73r206,fg73r110,fg73r207],[1,988274087936,221018270528,1976548175872,2450728402944,2255307352064,6485400059548,988274087936,6487162880000,118479183872,2059886301184,731227157504,61391894508,2255307352064,6398784362640,118147406092,86035009661,2961979596800,254223379962]⟩,⟨[fg73r158,fg73r167,fg73r176,fg73r141,fg73r35,fg73r208,fg73r103,fg73r58,fg73r125,fg73r104,fg73r161,fg73r128,fg73r166,fg73r200,fg73r111,fg73r206,fg73r203,fg73r110,fg73r181],[1,988274087936,221018270528,1976548175872,2450728402944,2001083972102,6485400059548,988274087936,6487162880000,118479183872,2059886301184,731227157504,6398784362640,2255307352064,118147406092,86035009661,254223379962,2961979596800,61391894508]⟩,⟨[fg73r158,fg73r167,fg73r176,fg73r35,fg73r93,fg73r200,fg73r103,fg73r58,fg73r125,fg73r104,fg73r128,fg73r177,fg73r173,fg73r178,fg73r179,fg73r209,fg73r38,fg73r110,fg73r181],[1,988274087936,221018270528,474180227072,4036434477056,2255307352064,3862955013932,988274087936,6487162880000,118479183872,731227157504,86035009661,2622445045616,118147406092,254223379962,2255307352064,2059886301184,2961979596800,61391894508]⟩,⟨[fg73r158,fg73r167,fg73r176,fg73r141,fg73r200,fg73r103,fg73r58,fg73r35,fg73r125,fg73r104,fg73r161,fg73r128,fg73r177,fg73r173,fg73r178,fg73r179,fg73r209,fg73r110,fg73r181],[1,988274087936,221018270528,1976548175872,2255307352064,3862955013932,988274087936,2450728402944,6487162880000,118479183872,2059886301184,731227157504,86035009661,2622445045616,118147406092,254223379962,2255307352064,2961979596800,61391894508]⟩,⟨[fg73r158,fg73r210,fg73r31,fg73r128,fg73r194,fg73r211,fg73r125,fg73r103,fg73r58,fg73r193,fg73r166,fg73r212,fg73r104,fg73r107,fg73r213,fg73r169,fg73r206,fg73r110,fg73r157],[3,727554524928,1940145399808,2193681472512,2059886301184,5962212896256,13499275743744,19456200178644,11924425792512,242518174976,8661899607984,-8264617372416,355437551616,762670139886,184175683524,354442218276,258105028983,8885938790400,1664459019120]⟩,⟨[fg73r158,fg73r214,fg73r212,fg73r125,fg73r31,fg73r193,fg73r103,fg73r58,fg73r104,fg73r166,fg73r211,fg73r194,fg73r128,fg73r162,fg73r122,fg73r123,fg73r206,fg73r110,fg73r215],[3,1455109049856,-8992171897344,14954384793600,1940145399808,970072699904,19456200178644,11924425792512,355437551616,10117008657840,5962212896256,2059886301184,2193681472512,762670139886,184175683524,354442218276,258105028983,8885938790400,1664459019120]⟩,⟨[fg73r158,fg73r104,fg73r216,fg73r212,fg73r35,fg73r125,fg73r211,fg73r103,fg73r58,fg73r215,fg73r194,fg73r166,fg73r128,fg73r162,fg73r122,fg73r123,fg73r206,fg73r110],[3,355437551616,970072699904,-7537062847488,1940145399808,13014239393792,5477176546304,19456200178644,10954353092608,1421940844144,2059886301184,7206790558128,2193681472512,762670139886,184175683524,354442218276,258105028983,8885938790400]⟩,⟨[fg73r158,fg73r125,fg73r141,fg73r194,fg73r217,fg73r182,fg73r103,fg73r218,fg73r173,fg73r104,fg73r212,fg73r128,fg73r107,fg73r138,fg73r119,fg73r165,fg73r110,fg73r189],[3,19461488640000,21908706185216,2059886301184,10954353092608,45757557770240,15708637644164,6447249246208,3747562534480,355437551616,-2059886301184,2193681472512,762670139886,184175683524,354442218276,258105028983,8885938790400,1421940844144]⟩,⟨[fg73r158,fg73r188,fg73r35,fg73r83,fg73r46,fg73r173,fg73r219,fg73r93,fg73r104,fg73r212,fg73r128,fg73r107,fg73r138,fg73r119,fg73r220,fg73r165,fg73r110,fg73r189],[1,9451985143808,7949617195008,2059886301184,2964822263808,6485400059548,2066689513684,7989530828800,118479183872,2964822263808,731227157504,254223379962,61391894508,118147406092,2964822263808,86035009661,2961979596800,-438882476336]⟩,⟨[fg73r158,fg73r221,fg73r128,fg73r167,fg73r125,fg73r189,fg73r103,fg73r58,fg73r212,fg73r166,fg73r104,fg73r83,fg73r222,fg73r107,fg73r138,fg73r119,fg73r31,fg73r165,fg73r110],[1,3797376847872,731227157504,2649872398336,6487162880000,886053722832,6485400059548,2649872398336,-4984794931200,7347144816784,118479183872,2059886301184,4984794931200,254223379962,61391894508,118147406092,2609958764544,86035009661,2961979596800]⟩,⟨[fg73r158,fg73r167,fg73r196,fg73r125,fg73r223,fg73r35,fg73r103,fg73r31,fg73r166,fg73r189,fg73r83,fg73r128,fg73r107,fg73r138,fg73r119,fg73r58,fg73r165,fg73r110,fg73r212],[1,10838857783296,118479183872,34617163759616,14124240031744,8669208576,6485400059548,21241660272640,25389076650128,4743588047568,2059886301184,731227157504,254223379962,61391894508,118147406092,10838857783296,86035009661,2961979596800,-14005760847872]⟩,⟨[fg73r158,fg73r166,fg73r167,fg73r139,fg73r224,fg73r103,fg73r58,fg73r93,fg73r35,fg73r104,fg73r212,fg73r38,fg73r107,fg73r138,fg73r119,fg73r125,fg73r165,fg73r110,fg73r189],[5,13951462996688,9451985143808,3656135787520,13531844112384,32427000297740,9451985143808,2139713568768,11392130543616,592395919360,-13531844112384,17611703080960,1271116899810,306959472540,590737030460,32435814400000,430175048305,14809897984000,2531580190224]⟩,⟨[fg73r158,fg73r125,fg73r190,fg73r35,fg73r161,fg73r219,fg73r25,fg73r173,fg73r104,fg73r212,fg73r128,fg73r107,fg73r138,fg73r119,fg73r225,fg73r165,fg73r110,fg73r189],[1,6487162880000,9451985143808,7949617195008,2059886301184,2066689513684,5929644527616,6485400059548,118479183872,2964822263808,731227157504,254223379962,61391894508,118147406092,2964822263808,86035009661,2961979596800,-438882476336]⟩,⟨[fg73r158,fg73r31,fg73r35,fg73r194,fg73r211,fg73r212,fg73r103,fg73r58,fg73r104,fg73r166,fg73r125,fg73r105,fg73r128,fg73r162,fg73r112,fg73r111,fg73r226,fg73r110,fg73r227],[5,1940145399808,1940145399808,4079858968576,9451985143808,-13531844112384,32427000297740,18903970287616,592395919360,13951462996688,22983829256192,970072699904,2686063087616,1271116899810,306959472540,590737030460,430175048305,14809897984000,2531580190224]⟩,⟨[fg73r158,fg73r228,fg73r194,fg73r141,fg73r229,fg73r230,fg73r219,fg73r125,fg73r173,fg73r212,fg73r114,fg73r107,fg73r197,fg73r231,fg73r161,fg73r206,fg73r139,fg73r232],[9,1066312654848,5229773240320,19013814876160,10578392516608,26660659038208,18758303018868,26392243607552,58368600535932,80083767148544,26657816371200,2288010419658,552527050572,1063326654828,5348619276288,774315086949,14045233001472,-14613068835504]⟩,⟨[fg73r158,fg73r233,fg73r230,fg73r194,fg73r234,fg73r212,fg73r219,fg73r235,fg73r173,fg73r236,fg73r105,fg73r66,fg73r107,fg73r197,fg73r231,fg73r206,fg73r110,fg73r232],[1,59239591936,1820518111232,7989530828800,9154078824448,7218498248704,3291969038548,1884092307456,6485400059548,4666644768768,731227157504,20446251870208,254223379962,61391894508,118147406092,86035009661,2961979596800,-1502301472560]⟩,⟨[fg73r158,fg73r233,fg73r237,fg73r93,fg73r238,fg73r236,fg73r212,fg73r219,fg73r239,fg73r173,fg73r143,fg73r128,fg73r107,fg73r197,fg73r231,fg73r206,fg73r110,fg73r232],[1,59239591936,2021358699008,5258753661952,2730777166848,1676515739904,1952721580800,42488147668,650907193600,6485400059548,1029943150592,1761170308096,254223379962,61391894508,118147406092,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r158,fg73r233,fg73r212,fg73r93,fg73r238,fg73r240,fg73r173,fg73r219,fg73r125,fg73r241,fg73r143,fg73r128,fg73r107,fg73r197,fg73r231,fg73r206,fg73r110,fg73r232],[41,7497149213696,80498511147008,322043744970752,5527019010048,10136651888640,265901402441468,2615866722804,254919640059904,335418151206912,42227669174272,72207982631936,10423158578442,2517067674828,4844043649772,3527435396101,121441163468800,-9111135865008]⟩,⟨[fg73r158,fg73r238,fg73r212,fg73r194,fg73r193,fg73r35,fg73r103,fg73r173,fg73r242,fg73r125,fg73r105,fg73r93,fg73r107,fg73r197,fg73r231,fg73r206,fg73r110,fg73r232],[3,9451985143808,-557518352384,3522340616192,6487162880000,4944881297408,12703901746564,6752298432080,355437551616,557518352384,2193681472512,10994266726400,762670139886,184175683524,354442218276,258105028983,8885938790400,-1316647429008]⟩,⟨[fg73r158,fg73r233,fg73r125,fg73r229,fg73r25,fg73r212,fg73r103,fg73r35,fg73r173,fg73r161,fg73r128,fg73r107,fg73r197,fg73r231,fg73r225,fg73r206,fg73r110,fg73r232],[1,59239591936,6487162880000,3940522940416,-9832447234048,1393883000832,1075189012268,1521031393280,5410211047280,2059886301184,731227157504,254223379962,61391894508,118147406092,801487081472,86035009661,2961979596800,-1031278395696]⟩,⟨[fg73r158,fg73r243,fg73r212,fg73r237,fg73r173,fg73r103,fg73r241,fg73r35,fg73r93,fg73r143,fg73r128,fg73r107,fg73r197,fg73r231,fg73r125,fg73r206,fg73r110,fg73r232],[1,59239591936,-1168774388736,576378469376,284896268144,6200503791404,7687972168704,7831138011136,9174322667520,1029943150592,1761170308096,254223379962,61391894508,118147406092,8856746557440,86035009661,2961979596800,890714646480]⟩,⟨[fg73r158,fg73r125,fg73r166,fg73r242,fg73r35,fg73r241,fg73r103,fg73r194,fg73r193,fg73r212,fg73r105,fg73r93,fg73r107,fg73r197,fg73r231,fg73r206,fg73r110,fg73r232],[3,19461488640000,2699686711728,355437551616,23848851585024,14177977715712,19456200178644,3522340616192,1761170308096,-5283510924288,2193681472512,20446251870208,762670139886,184175683524,354442218276,258105028983,8885938790400,2227846999920]⟩,⟨[fg73r158,fg73r244,fg73r31,fg73r125,fg73r212,fg73r230,fg73r219,fg73r245,fg73r173,fg73r143,fg73r128,fg73r107,fg73r197,fg73r231,fg73r171,fg73r206,fg73r110,fg73r232],[3,355437551616,2115569307648,10159227105280,37233366220800,14156274931712,6252767672956,7012646332416,19456200178644,3089829451776,5283510924288,762670139886,184175683524,354442218276,26084161794048,258105028983,8885938790400,-4871022945168]⟩,⟨[fg73r158,fg73r244,fg73r125,fg73r173,fg73r245,fg73r212,fg73r219,fg73r31,fg73r230,fg73r143,fg73r128,fg73r107,fg73r197,fg73r231,fg73r171,fg73r206,fg73r110,fg73r232],[3,355437551616,10159227105280,19456200178644,7012646332416,37233366220800,6252767672956,2115569307648,14156274931712,3089829451776,5283510924288,762670139886,184175683524,354442218276,26084161794048,258105028983,8885938790400,-4871022945168]⟩,⟨[fg73r158,fg73r228,fg73r194,fg73r141,fg73r229,fg73r125,fg73r219,fg73r230,fg73r173,fg73r212,fg73r114,fg73r162,fg73r246,fg73r169,fg73r161,fg73r165,fg73r139,fg73r199],[9,1066312654848,5229773240320,19013814876160,10578392516608,26392243607552,18758303018868,26660659038208,58368600535932,80083767148544,26657816371200,2288010419658,552527050572,1063326654828,5348619276288,774315086949,14045233001472,14613068835504]⟩]
private theorem fg73k10:WidePrice73.allOkay73 18 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r158,fg73r233,fg73r212,fg73r31,fg73r125,fg73r194,fg73r238,fg73r103,fg73r173,fg73r105,fg73r141,fg73r162,fg73r246,fg73r169,fg73r229,fg73r165,fg73r110,fg73r199],[3,177718775808,4181649002496,10423325513728,7607884918784,3522340616192,5926801860608,3225567036804,16230633141840,2193681472512,1363707680768,762670139886,184175683524,354442218276,5894766960640,258105028983,8885938790400,3093835187088]⟩,⟨[fg73r158,fg73r243,fg73r173,fg73r193,fg73r230,fg73r103,fg73r125,fg73r35,fg73r93,fg73r143,fg73r128,fg73r162,fg73r246,fg73r169,fg73r212,fg73r165,fg73r110,fg73r199],[1,59239591936,5410211047280,576378469376,2562657389568,1075189012268,6294089167872,143165842432,9174322667520,1029943150592,1761170308096,254223379962,61391894508,118147406092,6519197779968,86035009661,2961979596800,1031278395696]⟩,⟨[fg73r158,fg73r244,fg73r31,fg73r125,fg73r212,fg73r230,fg73r219,fg73r245,fg73r173,fg73r143,fg73r128,fg73r162,fg73r246,fg73r169,fg73r171,fg73r165,fg73r110,fg73r199],[3,355437551616,2115569307648,10159227105280,37233366220800,14156274931712,6252767672956,7012646332416,19456200178644,3089829451776,5283510924288,762670139886,184175683524,354442218276,26084161794048,258105028983,8885938790400,4871022945168]⟩,⟨[fg73r158,fg73r244,fg73r31,fg73r173,fg73r245,fg73r125,fg73r219,fg73r212,fg73r230,fg73r143,fg73r128,fg73r162,fg73r246,fg73r169,fg73r171,fg73r165,fg73r110,fg73r199],[3,355437551616,2115569307648,19456200178644,7012646332416,10159227105280,6252767672956,37233366220800,14156274931712,3089829451776,5283510924288,762670139886,184175683524,354442218276,26084161794048,258105028983,8885938790400,4871022945168]⟩,⟨[fg73r158,fg73r228,fg73r194,fg73r141,fg73r229,fg73r125,fg73r219,fg73r173,fg73r212,fg73r230,fg73r114,fg73r162,fg73r170,fg73r169,fg73r161,fg73r165,fg73r139,fg73r247],[9,1066312654848,5229773240320,19013814876160,10578392516608,26392243607552,18758303018868,58368600535932,80083767148544,26660659038208,26657816371200,2288010419658,552527050572,1063326654828,5348619276288,774315086949,14045233001472,14613068835504]⟩,⟨[fg73r158,fg73r233,fg73r212,fg73r229,fg73r193,fg73r230,fg73r238,fg73r103,fg73r173,fg73r125,fg73r194,fg73r128,fg73r162,fg73r170,fg73r169,fg73r165,fg73r110,fg73r247],[15,888593879040,44284818132992,24604086646784,493733171200,11688286560256,11127184338944,16127835184020,81153165709200,63364787961856,10299431505920,10968407362560,3813350699430,920878417620,1772211091380,1290525144915,44429693952000,15469175935440]⟩,⟨[fg73r158,fg73r243,fg73r125,fg73r173,fg73r248,fg73r143,fg73r103,fg73r229,fg73r35,fg73r161,fg73r128,fg73r162,fg73r170,fg73r169,fg73r212,fg73r165,fg73r110,fg73r247],[1,59239591936,6870467637248,5410211047280,993139460096,734574614528,1075189012268,2145896398848,719544311808,590737072128,1465801772032,254223379962,61391894508,118147406092,-592395919360,86035009661,2961979596800,1031278395696]⟩,⟨[fg73r158,fg73r244,fg73r230,fg73r125,fg73r212,fg73r245,fg73r219,fg73r31,fg73r173,fg73r143,fg73r128,fg73r162,fg73r170,fg73r169,fg73r171,fg73r165,fg73r110,fg73r247],[3,355437551616,14156274931712,10159227105280,37233366220800,7012646332416,6252767672956,2115569307648,19456200178644,3089829451776,5283510924288,762670139886,184175683524,354442218276,26084161794048,258105028983,8885938790400,4871022945168]⟩,⟨[fg73r158,fg73r244,fg73r31,fg73r173,fg73r245,fg73r125,fg73r219,fg73r212,fg73r230,fg73r143,fg73r128,fg73r162,fg73r170,fg73r169,fg73r171,fg73r165,fg73r110,fg73r247],[3,355437551616,2115569307648,19456200178644,7012646332416,10159227105280,6252767672956,37233366220800,14156274931712,3089829451776,5283510924288,762670139886,184175683524,354442218276,26084161794048,258105028983,8885938790400,4871022945168]⟩,⟨[fg73r158,fg73r194,fg73r212,fg73r211,fg73r249,fg73r229,fg73r230,fg73r58,fg73r125,fg73r105,fg73r104,fg73r35,fg73r128,fg73r162,fg73r138,fg73r119,fg73r206,fg73r110,fg73r250],[1,871404519424,-570239218880,877764952672,-6485400059548,901766624672,392976751072,1755529905344,5216421176256,277163628544,118479183872,2357860506432,454063528960,254223379962,61391894508,118147406092,86035009661,2961979596800,-6575340455980]⟩,⟨[fg73r158,fg73r194,fg73r251,fg73r211,fg73r229,fg73r230,fg73r212,fg73r58,fg73r125,fg73r105,fg73r104,fg73r35,fg73r128,fg73r162,fg73r138,fg73r119,fg73r206,fg73r110,fg73r252],[3,2614213558272,6485400059548,2633294858016,2705299874016,1178930253216,-1710717656640,5266589716032,15649263528768,831490885632,355437551616,7073581519296,1362190586880,762670139886,184175683524,354442218276,258105028983,8885938790400,-13240621308392]⟩,⟨[fg73r158,fg73r194,fg73r212,fg73r211,fg73r229,fg73r253,fg73r230,fg73r58,fg73r125,fg73r105,fg73r104,fg73r35,fg73r128,fg73r162,fg73r138,fg73r119,fg73r206,fg73r110,fg73r254],[1,871404519424,-570239218880,877764952672,901766624672,6485400059548,392976751072,1755529905344,5216421176256,277163628544,118479183872,2357860506432,454063528960,254223379962,61391894508,118147406092,86035009661,2961979596800,89940396432]⟩]
private theorem fg73k11:WidePrice73.allOkay73 18 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r158,fg73r176,fg73r35,fg73r167,fg73r193,fg73r255,fg73r103,fg73r58,fg73r125,fg73r194,fg73r104,fg73r105,fg73r31,fg73r256,fg73r202,fg73r123,fg73r165,fg73r257,fg73r110,fg73r166],[15,30378962282688,34176391630848,28355955431424,22983829256192,10148883084288,97281000893220,28355955431424,97307443200000,17611703080960,1777187758080,10968407362560,11192562374656,6335532384858,920878417620,1772211091380,1290525144915,3813350699430,44429693952000,41854388990064]⟩,⟨[fg73r158,fg73r176,fg73r35,fg73r167,fg73r193,fg73r255,fg73r103,fg73r58,fg73r125,fg73r194,fg73r104,fg73r105,fg73r31,fg73r204,fg73r258,fg73r166,fg73r111,fg73r206,fg73r110,fg73r207],[15,30378962282688,34176391630848,28355955431424,22983829256192,10148883084288,97281000893220,28355955431424,97307443200000,17611703080960,1777187758080,10968407362560,11192562374656,920878417620,10148883084288,41854388990064,1772211091380,1290525144915,44429693952000,3813350699430]⟩,⟨[fg73r158,fg73r176,fg73r35,fg73r167,fg73r193,fg73r259,fg73r103,fg73r58,fg73r125,fg73r194,fg73r104,fg73r105,fg73r31,fg73r166,fg73r255,fg73r111,fg73r206,fg73r257,fg73r110,fg73r181],[15,30378962282688,34176391630848,28355955431424,22983829256192,6335532384858,97281000893220,28355955431424,97307443200000,17611703080960,1777187758080,10968407362560,11192562374656,41854388990064,10148883084288,1772211091380,1290525144915,3813350699430,44429693952000,920878417620]⟩,⟨[fg73r158,fg73r176,fg73r35,fg73r167,fg73r260,fg73r255,fg73r103,fg73r58,fg73r125,fg73r194,fg73r104,fg73r105,fg73r128,fg73r177,fg73r173,fg73r178,fg73r100,fg73r257,fg73r110,fg73r181],[1,898947283760,3967901411352,1327238594552,831841465372,254223379962,5896742053628,1327238594552,4503212174324,1016893519848,118479183872,495397129180,235830028324,86035009661,588658005920,118147406092,1983950705676,254223379962,2961979596800,61391894508]⟩]
private theorem fg73k12:WidePrice73.allOkay73 19 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r158,fg73r167,fg73r176,fg73r35,fg73r200,fg73r125,fg73r58,fg73r173,fg73r104,fg73r161,fg73r128,fg73r261,fg73r260,fg73r262,fg73r203,fg73r263,fg73r185,fg73r264,fg73r110,fg73r265],[3,2964822263808,663054811584,6560315809876,1471554576438,15115582910296,2964822263808,19456200178644,355437551616,1833753173848,2193681472512,354442218276,5137775128660,184175683524,762670139886,552527050572,4345905729704,258105028983,8885938790400,19685191549836]⟩]
private theorem fg73k13:WidePrice73.allOkay73 20 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r158,fg73r176,fg73r35,fg73r167,fg73r193,fg73r255,fg73r194,fg73r58,fg73r125,fg73r173,fg73r104,fg73r105,fg73r31,fg73r266,fg73r100,fg73r267,fg73r257,fg73r268,fg73r269,fg73r110,fg73r265],[3,6060605816944,6858058285560,5663597766488,4573985891848,1471554576438,3522340616192,5663597766488,19423522041016,19456200178644,355437551616,2193681472512,2208139195744,354442218276,37966598984,184175683524,762670139886,552527050572,258105028983,8885938790400,27781518057876]⟩,⟨[fg73r158,fg73r173,fg73r176,fg73r200,fg73r31,fg73r270,fg73r167,fg73r58,fg73r105,fg73r125,fg73r35,fg73r66,fg73r271,fg73r104,fg73r100,fg73r272,fg73r273,fg73r274,fg73r269,fg73r110,fg73r265],[3,19456200178644,4587200348752,552527050572,1625205948920,1471554576438,4926895032392,4926895032392,2193681472512,16845062471680,7963112386704,7091633068680,184175683524,355437551616,2616426168320,762670139886,354442218276,5886218305752,258105028983,8885938790400,25571409855588]⟩,⟨[fg73r158,fg73r173,fg73r176,fg73r200,fg73r31,fg73r270,fg73r167,fg73r58,fg73r105,fg73r125,fg73r35,fg73r66,fg73r261,fg73r104,fg73r272,fg73r100,fg73r267,fg73r274,fg73r269,fg73r110,fg73r265],[1,6485400059548,1390082439824,236294812184,55290115480,438399063486,1572806172584,1572806172584,731227157504,5371798223480,2758609052888,1738448145640,118147406092,118479183872,254223379962,1115364656520,61391894508,1753596253944,86035009661,2961979596800,8315326770556]⟩]
private theorem fg73k14:WidePrice73.allOkay73 21 fg73c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G1024Psi73psiex1207a0n0R:JRulesB72 .e .psi 1024 ⟨7949617195008,7949617195008,-7989530828800,1755529905344,4731632974656,-6487162880000,-1209292358464,0,6485400059548,0,118479183872,731227157504,-2622445045616,0,254223379962,0,61391894508⟩ 118147406092 86035009661:=by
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 0 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x3 d1x3 bzero
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 1 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x3 d1x4 bzero
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 2 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x4 d1x3 bzero
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 3 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x4 d1x4 bzero
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 0 ζ d2x1 hz.hw ez az h.q.hr h.q.hc erz h.q.hv.1 bone ezr h.q.hL z0x1 d0x1 d1x1 d2x0 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 1 ζ rb h.limit ez ezr h.q.hv.2 h.q.hc d2x1 d2x0 ut h.q.hL z0x1 d0x1 h.q.hi d1x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 2 ζ d2x3 erz h.q.hv.1 h.q.hi h.q.hc hz.hw h.q.hr d2x0 ut h.q.hL z0x1 d0x1 h.limit d1x1 bzero z0x0
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d2x0)
      ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d2x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 3 ζ h.q.hr erz h.q.he.1 d2x0 h.q.hc h.q.hi d4x0 h.q.hv.1 ut h.q.hL z0x1 d0x1 h.limit d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 4 ζ h.limit d4x1 re erz h.q.hi h.q.hc d2x0 h.q.hv.1 ut h.q.hL z0x1 d0x1 h.q.hr d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 5 ζ d2x3 d4x0 erz h.q.hi h.q.hc h.q.hv.1 h.q.he.1 ezr ut h.q.hL z0x1 d0x1 h.q.hr d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 6 ζ d4x0 erz re h.q.hi h.q.hc d2x0 h.limit h.q.hv.1 ut h.q.hL z0x1 d0x1 h.q.hr d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 7 ζ d4x0 erz h.q.hi h.limit h.q.he.1 h.q.hc d2x0 h.q.hv.1 ut h.q.hL z0x1 d0x1 h.q.hr d1x1 bzero z0x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d2x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 8 ζ h.q.hr h.q.hi h.q.he.1 h.q.hv.1 d2x0 h.q.hc d3x0 d4x0 ut h.q.hL z0x1 d0x1 erz d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 9 ζ d3x0 d4x1 h.q.hv.1 h.q.hi h.q.hr h.q.hc h.q.he.1 ezr ut h.q.hL z0x1 d0x1 erz d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 10 ζ d2x3 d4x0 h.q.hi h.q.hv.1 h.q.hr h.q.hc ezr h.q.he.1 ut h.q.hL z0x1 d0x1 erz d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 11 ζ d4x0 h.q.hi h.q.hv.1 h.q.hr h.q.hc h.q.he.1 d3x0 ezr ut h.q.hL z0x1 d0x1 erz d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 12 ζ d4x0 d3x0 h.q.hi h.q.hv.1 d2x2 h.q.hc d2x0 h.q.hr ut h.q.hL z0x1 d0x1 erz d1x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 13 ζ d2x3 d2x0 h.q.hi re erz h.q.hc d2x2 h.q.hv.1 ut h.q.hL z0x1 d0x1 d1x1 bzero z0x0
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact False.elim (WidePrice73.f8 fg73k5 0 h.so hz.hw h.q.he.1 d3x0 h.q.hv.2 h.b0 az h.q.hv.1 z0x0)
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d2x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d2x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 1 d4x0 d2x1)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 14 ζ h.limit h.q.hi h.q.hv.1 h.q.hr h.q.hc d4x0 erz d2x0 ut h.q.hL z0x1 d0x1 h.q.he.1 d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 15 ζ h.limit d4x1 erz h.q.hi h.q.he.1 h.q.hc h.q.hr ezr h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d0x1 d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 16 ζ d2x3 d4x0 h.q.hv.1 h.q.hr h.q.hc erz h.q.hi hz.hw d2x0 ut h.q.hL z0x1 d0x1 d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 17 ζ d4x0 h.q.hv.1 h.q.hi h.q.hr h.q.hc erz h.limit re d2x0 ut h.q.hL z0x1 d0x1 d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 18 ζ d4x0 h.limit h.q.hr h.q.hv.1 h.q.hc erz h.q.hi hz.hw d2x0 ut h.q.hL z0x1 d0x1 d1x1 bzero z0x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d2x0 d3x0)
      ·exact False.elim (WidePrice73.f3 fg73k2 1 d3x0 d2x1)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 19 ζ h.limit d3x0 h.q.he.1 h.q.hr h.q.hc d2x0 h.q.hi h.q.hv.1 ut h.q.hL z0x1 d0x1 erz d1x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 20 ζ h.limit d3x1 h.q.he.1 h.q.hr h.q.hc ezr erz h.q.hi h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d0x1 d1x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 21 ζ d2x3 d3x0 hz.hw h.q.hr h.q.hc erz h.q.hi d2x0 ut h.q.hL z0x1 d0x1 h.q.hv.1 d1x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 22 ζ d3x0 h.q.hi re h.q.hr h.q.hc erz h.limit d2x0 ut h.q.hL z0x1 d0x1 h.q.hv.1 d1x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 23 ζ d3x0 hz.hw h.limit h.q.hr h.q.hc erz h.q.hi d2x0 ut h.q.hL z0x1 d0x1 h.q.hv.1 d1x1 bzero z0x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 24 ζ hz.hw ez az h.q.hr h.q.hc erz h.q.hv.1 bone ezr d2x1 h.q.hL z0x1 d0x1 d1x2 d2x0 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 25 ζ h.limit ez ezr h.q.hv.2 h.q.hc d2x1 d2x0 ut rb h.q.hL z0x1 d0x1 h.q.hi d1x2 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 26 ζ erz h.q.hv.1 h.q.hi h.q.hc hz.hw h.q.hr d2x0 ut d2x3 h.q.hL z0x1 d0x1 h.limit d1x2 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 27 ζ ezr h.q.hv.1 erz h.q.hc h.q.hi h.q.he.2 h.pay.pole.1 un d2x3 h.q.hL z0x1 d0x1 h.limit d1x2 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 28 ζ d2x0 h.q.hi re erz h.q.hc d2x2 h.q.hv.1 ut d2x3 h.q.hL z0x1 d0x1 d1x2 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 29 ζ rb ez ezr un h.q.hc h.limit h.pay.pole.1 re d2x3 h.q.hL z0x1 d0x1 h.q.hi d1x2 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 30 ζ erz ez ezr h.q.he.2 h.q.hc h.limit h.pay.pole.1 un d2x3 h.q.hL z0x1 d0x1 h.q.hi d1x2 bzero z0x0
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 4 ζ hz.hw ezr h.q.hc h.q.hv.1 erz um bone rb h.q.hL z0x1 d0x2 ez d1x1 bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 5 ζ hz.hw ezr h.q.hc h.q.hv.1 erz um bone rb h.q.hL z0x1 d0x2 ez d1x2 bzero z0x0
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 31 ζ d2x1 hz.hw ez az h.q.hr h.q.hc erz h.q.hv.1 bone ezr h.q.hL z0x1 d0x1 d1x1 d2x0 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 0 ζ rb h.limit ez ezr h.q.hv.2 h.q.hc d2x1 d2x0 ut h.q.hL z0x1 d0x1 h.q.hi d1x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 1 ζ d2x3 erz h.q.hv.1 h.q.hi h.q.hc hz.hw h.q.hr d2x0 ut h.q.hL z0x1 d0x1 h.limit d1x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 2 ζ d2x3 ezr h.q.hv.1 erz h.q.hc h.q.hi h.q.he.2 h.pay.pole.1 un h.q.hL z0x1 d0x1 h.limit d1x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 3 ζ d2x3 d2x0 h.q.hi re erz h.q.hc d2x2 h.q.hv.1 ut h.q.hL z0x1 d0x1 d1x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 4 ζ d2x3 rb ez ezr un h.q.hc h.limit h.pay.pole.1 re h.q.hL z0x1 d0x1 h.q.hi d1x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 5 ζ d2x3 erz ez ezr h.q.he.2 h.q.hc h.limit h.pay.pole.1 un h.q.hL z0x1 d0x1 h.q.hi d1x1 bzero z0x0
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 6 ζ rb hz.hw ezr h.q.hc h.q.hv.1 erz um bone h.q.hL z0x1 d0x1 ez d1x1 bzero z0x0
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 7 ζ h.q.he.2 ez kwz h.q.hc h.q.hi uk h.pay.pos ut h.q.hL z0x1 d0x2 kz d1x2 bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 8 ζ ez kwz h.q.hc h.q.hi uk h.pay.pos ut h.q.he.2 h.q.hL z0x1 d0x2 kz d1x2 bzero z0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d0x0 d1x0)
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 9 ζ ez kwz h.q.hc h.q.hi uk h.pay.pos ut h.q.he.2 h.q.hL z0x1 d0x2 kz d1x2 bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 10 ζ ez kwz h.q.hc h.q.hi uk h.pay.pos ut h.q.he.2 h.q.hL z0x1 d0x2 kz d1x2 bzero z0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d0x0 d1x0)
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 d0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 11 ζ h.q.he.2 ez kwz h.q.hc h.q.hi uk h.pay.pos ut h.q.hL z0x1 d0x1 kz d1x1 bzero d0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 6 ζ h.q.hi d1x0 h.q.he.2 h.q.hK h.q.hc h.q.hv.2 h.pay.pos uv ut h.q.hL z0x1 d0x1 jetCost bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 0 ζ z0x0 d1x0 h.q.he.2 h.so h.q.ha h.q.hc h.b0 h.q.hi av h.pay.pos h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d0x1 jetCost bzero hg
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 7 ζ h.so d0x0 h.q.he.2 h.q.hi h.q.hv.2 h.q.hc h.b0 d1x0 h.pay.pos uv ut h.q.hL z0x1 d0x2 jetCost bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 1 ζ h.so z0x0 h.q.he.2 h.q.hv.1 h.q.hi h.q.hc h.b0 av d1x0 h.pay.pos h.pay.pole.1 un h.q.hL z0x1 d0x2 jetCost bzero hg
   ·exact False.elim (WidePrice73.f3 fg73k2 3 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 4 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 5 z0x0 d0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 8 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 d1x0 h.pay.pos uv ut h.q.hL z0x1 d0x2 jetCost bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 2 ζ h.so z0x0 h.q.he.2 h.q.hv.1 h.q.hi h.q.hc h.b0 av d1x0 h.pay.pos h.pay.pole.1 un h.q.hL z0x1 d0x2 jetCost bzero hg
   ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 7 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 8 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 9 d0x1 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 9 ζ h.pay.pos h.so ie h.q.he.2 her h.q.hc h.b0 cm h.q.hi uv ut d0x1 z0x2 d0x2 jetCost bzero z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 3 ζ hw h.pay.floor ie h.q.he.2 her h.q.hc av cm h.q.hi uv ut h.q.hL z0x2 d0x1 jetCost bzero d0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 10 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 11 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 12 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 4 ζ hw h.pay.floor ie av h.q.he.2 her h.q.hc ut cm uv h.q.hi h.q.hL z0x2 d0x1 jetCost bzero z0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 13 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 14 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 15 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 5 ζ hw h.pay.floor ie av h.q.he.2 her h.q.hc uv cm h.q.hi ut h.q.hL z0x1 d0x1 jetCost bzero z0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 0 ζ hk h.q.hi h.so h.q.ha d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pos h.pay.pole.1 h.q.hv.1 d1x0 wax1 d0x1 d1x1 lmu bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 6 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pos uv ut d1x0 wax1 d0x1 d1x1 lmu bzero hg
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 1 ζ hk h.q.hi h.so h.q.ha d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pos h.pay.pole.1 h.q.hv.1 wax3 d1x0 hg d0x3 d1x3 bzero wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 7 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pos uv ut wax3 d1x0 hg d0x3 d1x3 bzero wax1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 2 ζ hk h.q.hi h.so h.q.ha d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pos h.pay.pole.1 h.q.hv.1 hg d2x0 d0x3 d1x3 lmu bzero wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 8 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 h.pay.pos uv ut hg d2x0 d0x3 d1x3 lmu bzero wax3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 3 ζ hk h.q.hi h.so rv d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pos h.pay.pole.1 ut d1x2 cm d0x2 re lmu bzero wax2
    ·have d3x0:=d2x0
     have d4x0:=d2x0
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 9 ζ h.so hk h.q.hi d5x0 d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pos ut d1x2 cm d0x2 wax0 d6x0 um bzero wax2
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases step53 k (0) with d9x0|d9x0
       ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
        ·rcases step53 i (0) with d11x0|d11x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 10 ζ re h.q.hv.1 hk h.q.hc h.b0 h.so d10x0 h.pay.pos ut d1x2 cm d0x2 wax0 d9x0 d11x0 bzero wax2
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 11 ζ h.so re d10x0 ie h.q.hc h.b0 hk h.pay.pos ut d1x2 cm d0x2 wax0 d11x0 h.q.he.2 bzero wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 12 ζ um d10x4 d10x1 h.q.hc h.q.he.2 ie h.pay.pos d10x3 d9x0 d1x2 cm d0x2 wax0 hk bzero wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 13 ζ hk re d5x0 h.q.hc h.q.hi h.pay.pos ue ut d1x2 cm d0x2 wax0 d9x0 h.q.he.2 bzero wax2
     ·have vr:=hv d5x0
      rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 10 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi h.q.he.2 h.pay.pos uv ut d1x2 cm d0x2 wax0 d6x0 bzero wax2
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
       ·exact False.elim (WidePrice73.f2 fg73k1 0 vr h.q.he.2 d9x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 14 ζ d9x0 ie h.q.hi h.q.hc h.b0 h.so h.pay.pos uv ut d1x2 cm d0x2 wax0 hk h.q.he.2 bzero wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k14 0 ζ hk h.q.hi h.so h.q.ha d0x0 av h.b0 h.q.he.2 cm h.pay.pos h.pay.pole.1 h.q.hv.1 y2 re y lmu2 d1x0 y3 bzero g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k14 1 ζ cm hk d1x0 h.q.hv.1 d0x0 h.so h.b0 h.pay.pole.1 h.q.he.2 h.q.hi un y h.pay.pos re lmu2 y2 av y3 bzero g0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k14 2 ζ cm hk d0x0 h.q.hv.1 d1x0 h.so h.b0 h.pay.pole.1 h.q.he.2 h.q.hi un y2 h.pay.pos lmu re y av y3 bzero g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k13 0 ζ h.so hk h.q.hi d0x0 h.q.he.2 h.b0 cm h.pay.pos uv ut y2 rv y lmu2 d1x0 ue y3 bzero g0x0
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
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 11 ζ hw h.q.hv.1 ut av la h.q.he.2 h.q.hc h.b0 h.q.ha hg high.eq h.pay.pos wax1 wax2 d0x2 d1x2 bzero wax0
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases splitGap53 h.q.hp (by decide) (460) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 12 ζ d2x0 high.eq h.q.he.2 h.q.hv.1 h.q.ha h.q.hc h.b0 h.pay.pos hg la av ut h.q.hL wax1 d0x1 d1x1 bzero wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 13 ζ h.pay.pos d2x0 high.eq h.q.hi h.q.he.2 la h.q.hc h.b0 wax0 av hg ut h.q.hL wax1 d0x1 d1x1 bzero
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases step53 r (819) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·exact False.elim (WidePrice73.f8 fg73k5 3 h.b0 high.eq h.q.hv.1 d3x0 h.q.ha h.so hg d2x0 wax0)
     ·rcases step53 r (818) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f8 fg73k5 4 high.eq h.q.hv.1 h.b0 h.q.ha h.q.hv.2 d4x0 hg h.so wax0)
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases step53 k (613) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f6 fg73k4 0 h.so h.b0 d6x0 d4x0 h.q.hv.2 h.q.hv.1 wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 14 ζ h.q.he.2 h.q.hv.2 av d6x0 d3x0 h.q.hc d4x0 cm h.pay.pos high.eq ut wax1 wax3 d0x3 d1x3 bzero wax0
       ·exact False.elim (WidePrice73.f8 fg73k5 5 h.so h.q.hv.2 d5x2 h.q.hv.1 h.b0 hg high.eq d2x0 wax0)
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases splitGap53 h.q.hp (by decide) (409) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f2 fg73k1 1 d6x0 d2x0 h.q.he.2)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 15 ζ h.so h.b0 cm h.q.hc d6x0 h.q.he.2 h.q.hi h.pay.pos d4x0 bone wax1 wax3 d0x3 d5x0 d1x3 d3x0 wax0
       ·rcases splitGap53 h.q.hp (by decide) (409) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f2 fg73k1 2 h.q.he.2 d2x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 15 ζ d6x0 h.q.hi d4x0 h.q.he.1 cm g0x0 d3x0 h.pay.pos high.eq ut wax1 wax3 d0x3 d5x0 d1x3 bzero wax0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f2 fg73k1 3 d6x0 d5x1 ay)
        ·rcases step53 r (820) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 16 ζ d7x0 ut h.so h.q.he.2 wax0 h.q.hc h.b0 high.eq hg h.pay.pos d4x0 d5x1 wax1 wax3 d0x3 h.q.hv.1 d1x3 bzero
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 16 ζ ut h.q.hi h.q.he.2 d7x0 wax0 h.q.hc h.b0 cm h.pay.pos h.so wax1 wax3 d0x3 d4x0 d1x3 bzero d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 17 ζ h.so h.pay.floor h.q.he.2 d5x2 h.q.hi h.q.hc h.q.hv.1 hg wax0 d4x0 ut wax1 wax3 d0x3 h.b0 d1x3 bzero high.eq
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 18 ζ hg h.so d4x1 d4x2 h.q.hc h.b0 d3x0 h.q.hi h.pay.pos high.eq um wax1 wax3 d0x3 h.q.he.2 d1x3 bzero wax0
     ·rcases step53 r (820) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f5 fg73k3 0 d3x3 d3x1 d4x0 hg high.eq wax0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 19 ζ h.q.he.2 d4x0 h.q.hi uv g0x0 d3x0 cm h.pay.pos high.eq ut wax1 wax3 d0x3 d3x1 d1x3 bzero wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 20 ζ h.q.hv.1 h.q.hi av la high.eq h.q.hc h.b0 h.pay.pos hg h.q.he.2 h.pay.pole.1 ut h.q.hL wax2 d0x2 d1x2 bzero wax0
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
    rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 21 ζ d2x1 av h.q.hv.2 high.w2 lm g0x0 h.q.he.2 cm high.eq bone wax1 wax2 d0x2 uv d1x2 d2x0 wax0
    ·rcases splitGap53 h.q.hp (by decide) (340) with d3x0|d3x0
     ·exact False.elim (WidePrice73.f6 fg73k4 1 h.q.hv.1 h.q.hv.2 h.q.ha lm hg h.q.he.2 d3x0)
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (853) with d5x0|d5x0
       ·rcases step53 a (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 22 ζ d2x3 lm av d6x0 high.eq g0x0 d5x0 cm d3x0 h.pay.pole.1 un wax1 wax2 d0x2 d1x2 bzero wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 23 ζ d2x3 d6x0 d4x0 d2x2 d3x0 high.eq g0x0 d2x1 cm d2x0 ut wax1 wax2 d0x2 d1x2 bzero wax0
       ·rcases step53 p (3394) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 24 ζ d2x3 high.eq d4x0 d2x2 d6x0 cm g0x0 h.q.he.2 d5x0 d2x0 ut wax1 wax2 d0x2 d1x2 bzero wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 25 ζ d2x2 high.eq av h.q.ha h.q.hi h.q.hc cm d6x0 h.q.he.2 h.pay.pole.1 d4x0 wax1 wax2 d0x2 d1x2 bzero wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 26 ζ d2x3 h.q.he.2 high.w2 d4x0 high.eq h.q.hc h.q.hi cm uv ut wax1 wax2 d0x2 d4x1 d1x2 bzero wax0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 k (853) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f8 fg73k5 6 lm d3x0 g0x0 h.q.he.2 d2x1 d4x0 high.eq wax0)
      ·rcases step53 p (3394) with d5x0|d5x0
       ·rcases step53 a (0) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f9 fg73k6 0 d2x3 d4x0 d3x0 wax0 d6x0 d5x0 g0x0 d2x2 h.q.he.2 high.eq)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 27 ζ d2x3 high.eq d6x0 cm h.q.hc d4x0 h.q.hi d3x0 d2x0 ut wax1 wax2 d0x2 h.q.he.2 d1x2 bzero wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 28 ζ h.q.he.2 hg d5x0 h.q.hi d4x0 h.q.hc av h.q.ha high.eq h.pay.pole.1 d3x0 wax1 wax2 d0x2 d1x2 bzero wax0
     ·exact False.elim (WidePrice73.f6 fg73k4 2 h.q.hi d2x2 high.w2 h.q.he.2 d3x0 d3x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 29 ζ d2x3 h.q.hv.1 h.q.he.2 high.eq lm g0x0 d2x1 cm d2x0 ut wax1 wax2 d0x2 ie d1x2 bzero wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 30 ζ d2x3 h.q.he.2 cm d2x1 high.eq g0x0 h.q.hv.1 lm d2x0 ut wax1 wax2 d0x2 ie d1x2 bzero wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 31 ζ d2x1 av h.q.hv.2 high.w2 h.q.he.2 g0x0 lm cm high.eq bone h.q.hL y7 d0x1 uv d1x1 d2x0 wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 0 ζ d2x3 high.eq h.q.hv.1 h.q.he.2 av d2x2 h.q.hc cm h.pay.pole.1 h.q.hv.2 h.q.hL y7 d0x1 high.w2 d1x1 bzero wax0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 1 ζ d2x3 cm h.q.ha lm h.q.hc h.q.he.2 h.q.hi d3x0 d2x0 ut h.q.hL y7 d0x1 high.eq d1x1 bzero wax0
      ·exact False.elim (WidePrice73.f6 fg73k4 2 h.q.hi d2x2 high.w2 h.q.he.2 d3x0 d3x1)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 2 ζ d2x3 h.q.hv.1 h.q.he.2 high.eq lm g0x0 d2x1 cm d2x0 ut h.q.hL y7 d0x1 ie d1x1 bzero wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 3 ζ d2x3 h.q.hv.1 cm d2x1 h.q.he.2 g0x0 high.eq lm d2x0 ut h.q.hL y7 d0x1 ie d1x1 bzero wax0
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 4 ζ d2x1 av h.q.hv.2 high.w2 h.q.he.2 g0x0 cm high.eq lm bone h.q.hL wax1 d0x1 uv d1x1 d2x0 ge8
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 5 ζ d2x3 high.eq high.w2 h.q.ha lm d2x2 h.q.hc cm h.q.he.2 av ut h.q.hL wax1 d0x1 d1x1 bzero ge8
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 6 ζ d2x3 h.q.he.2 cm high.w5 d2x0 h.q.hc high.w2 h.q.hi uv ut h.q.hL wax1 d0x1 high.eq d1x1 bzero ge8
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 7 ζ d2x3 lm h.q.he.2 high.eq d2x1 g0x0 h.q.hv.1 cm d2x0 ut h.q.hL wax1 d0x1 ie d1x1 bzero ge8
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 8 ζ d2x3 h.q.hv.1 cm d2x1 h.q.he.2 g0x0 high.eq lm d2x0 ut h.q.hL wax1 d0x1 ie d1x1 bzero ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 9 ζ av high.eq la g0x1 high.w2 lm h.b0 h.q.he.2 h.pay.pole.1 h.pay.pos h.q.hi ut h.q.hL y y2 y3 bzero g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 10 ζ av g0x1 la high.w2 lm high.eq h.b0 h.q.he.2 h.pay.pole.1 h.pay.pos h.q.hi ut h.q.hL y y2 y3 bzero g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 11 ζ av high.eq la high.w2 g0x1 lm h.b0 h.q.he.2 h.pay.pole.1 h.pay.pos h.q.hi ut h.q.hL y y2 y3 bzero g0x0
