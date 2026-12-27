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
private noncomputable def fg73r2:FQ.R:=.lt (.v 0) (.k 0)
private noncomputable def fg73r3:FQ.R:=.le (.mul (4) (.k 1024)) (.v 0)
private noncomputable def fg73r4:FQ.R:=.lt (.v 0) (.mul (4) (.k 1024))
private noncomputable def fg73r5:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r6:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def fg73r7:FQ.R:=.le (.v 1) (.k 1024)
private noncomputable def fg73r8:FQ.R:=.le (.k 1024) (.v 0)
private noncomputable def fg73r9:FQ.R:=.le (.v 1) (.mul (2) (.k 1024))
private noncomputable def fg73r10:FQ.R:=.le (.v 1) (.mul (3) (.k 1024))
private noncomputable def fg73r11:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fg73r12:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def fg73r13:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r14:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r15:FQ.R:=.le (.v 0) (.sub (.v 1) (.mul (2) (.v 2)))
private noncomputable def fg73r16:FQ.R:=.le (.add (.sub (.v 1) (.mul (2) (.v 2))) (.k 1)) (.v 0)
private noncomputable def fg73r17:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fg73r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 1024))
private noncomputable def fg73r19:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r20:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 1024)
private noncomputable def fg73r21:FQ.R:=.le (.mul (2) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r22:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 1024)
private noncomputable def fg73r23:FQ.R:=.le (.mul (5) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r24:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r25:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 0)) (.v 1))
private noncomputable def fg73r26:FQ.R:=.eq (.v 0) (.sub (.v 2) (.v 1))
private noncomputable def fg73r27:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r28:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r29:FQ.R:=.le (.add (.v 4) (.v 3)) (.v 5)
private noncomputable def fg73r30:FQ.R:=.le (.v 0) (.k 172)
private noncomputable def fg73r31:FQ.R:=.le (.mul (2) (.add (.k 255) (.k 1))) (.sub (.v 2) (.v 5))
private noncomputable def fg73r32:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r33:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r34:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r35:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r36:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r37:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r38:FQ.R:=.le (.v 4) (.add (.v 5) (.v 1))
private noncomputable def fg73r39:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r40:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 7)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 1))) (.k 1))
private noncomputable def fg73r41:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r42:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r43:FQ.R:=.le (.sub (.mul (2) (.v 4)) (.mul (2) (.v 1))) (.v 7)
private noncomputable def fg73r44:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.k 1024)
private noncomputable def fg73r45:FQ.R:=.eq (.v 0) (.sub (.v 1) (.v 2))
private noncomputable def fg73r46:FQ.R:=.le (.v 0) (.k 169)
private noncomputable def fg73r47:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r48:FQ.R:=.le (.add (.v 4) (.v 5)) (.k 1)
private noncomputable def fg73r49:FQ.R:=.le (.v 6) (.sub (.mul (4) (.v 7)) (.k 1024))
private noncomputable def fg73r50:FQ.R:=.le (.sub (.mul (4) (.v 7)) (.mul (2) (.add (.v 1) (.v 4)))) (.v 6)
private noncomputable def fg73r51:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 4))) (.v 3)) (.sub (.mul (2) (.v 0)) (.v 2))
private noncomputable def fg73r52:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r53:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r54:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r55:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r56:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r57:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 1024))
private noncomputable def fg73r58:FQ.R:=.le (.k 1024) (.v 2)
private noncomputable def fg73r59:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r60:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r61:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 1024))
private noncomputable def fg73r62:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r63:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r64:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r65:FQ.R:=.le (.k 1024) (.v 7)
private noncomputable def fg73r66:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (152765399040000) (.sub (.v 0) (.v 1))) (.mul (140356638760960) (.v 1))) (.mul (-145234332876800) (.v 2))) (.mul (29716005781816) (.v 3))) (.mul (88208161898184) (.sub (.v 4) (.v 5)))) (.mul (-117924167680000) (.v 6))) (.mul (-18393760243400) (.sub (.v 7) (.v 5)))) (.mul (90599800631443) (.v 8))) (.mul (2153724116992) (.add (.v 9) (.mul (25) (.v 10))))) (.mul (10399800414208) (.v 11))) (.mul (4219240506964) (.v 12))) (.mul (375910196338) (.v 13))) (.mul (131839727744) (.v 14))) (.mul (4202920877618) (.v 15))) (.k 0)
private noncomputable def fg73r67:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r68:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r69:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r70:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r71:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r72:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r73:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r74:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r75:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r76:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r77:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r78:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r79:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r80:FQ.R:=.le (.mul (0) (.k 1024)) (.v 15)
private noncomputable def fg73r81:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r82:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r83:FQ.R:=.le (.sub (.v 11) (.k 2)) (.v 10)
private noncomputable def fg73r84:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 11))) (.mul (4) (.v 5))))
private noncomputable def fg73r85:FQ.R:=.le (.neg (.k 1024)) (.v 12)
private noncomputable def fg73r86:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 13)
private noncomputable def fg73r87:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 14)
private noncomputable def fg73r88:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r89:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 1024)
private noncomputable def fg73r90:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 14)
private noncomputable def fg73r91:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 15)
private noncomputable def fg73r92:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r93:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r94:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r95:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r96:FQ.R:=.le (.mul (2) (.v 5)) (.v 11)
private noncomputable def fg73r97:FQ.R:=.le (.neg (.k 1024)) (.v 13)
private noncomputable def fg73r98:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r99:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 15)
private noncomputable def fg73r100:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r101:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def fg73r102:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r103:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 1024))
private noncomputable def fg73r104:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 11))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r105:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def fg73r106:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 15)
private noncomputable def fg73r107:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def fg73r108:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r109:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r110:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def fg73r111:FQ.R:=.le (.v 11) (.k 0)
private noncomputable def fg73r112:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r113:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r114:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r115:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r116:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r117:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fg73r118:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r119:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r120:FQ.R:=.le (.v 16) (.mul (2) (.v 4))
private noncomputable def fg73r121:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r122:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def fg73r123:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r124:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r125:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 14)
private noncomputable def fg73r126:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 1024))
private noncomputable def fg73r127:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (152765399040000) (.sub (.v 0) (.v 1))) (.mul (140356638760960) (.v 1))) (.mul (-145234332876800) (.v 2))) (.mul (29716005781816) (.v 3))) (.mul (88208161898184) (.sub (.v 4) (.v 5)))) (.mul (-117924167680000) (.v 6))) (.mul (-18393760243400) (.sub (.v 7) (.v 5)))) (.mul (90599800631443) (.v 8))) (.mul (2153724116992) (.add (.v 9) (.mul (25) (.v 10))))) (.mul (10399800414208) (.v 11))) (.mul (-52847256446202) (.v 12))) (.mul (4219240506964) (.v 13))) (.mul (375910196338) (.v 14))) (.mul (131839727744) (.v 15))) (.mul (4202920877618) (.v 16))) (.k 0)
private noncomputable def fg73r128:FQ.R:=.le (.sub (.mul (2) (.v 12)) (.v 0)) (.v 4)
private noncomputable def fg73r129:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r130:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r131:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def fg73r132:FQ.R:=.le (.add (.mul (-12) (.k 1024)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r133:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fg73r134:FQ.R:=.le (.k 1024) (.v 12)
private noncomputable def fg73r135:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r136:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r137:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def fg73r138:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 16)
private noncomputable def fg73r139:FQ.R:=.le (.sub (.v 12) (.k 1024)) (.v 8)
private noncomputable def fg73r140:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 15)
private noncomputable def fg73r141:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r142:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 1024))) (.v 15)
private noncomputable def fg73r143:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r144:FQ.R:=.le (.mul (2) (.add (.k 255) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r145:FQ.R:=.le (.k 1024) (.v 14)
private noncomputable def fg73r146:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r147:FQ.R:=.le (.mul (2) (.k 1024)) (.v 13)
private noncomputable def fg73r148:FQ.R:=.le (.mul (0) (.k 1024)) (.v 16)
private noncomputable def fg73r149:FQ.R:=.le (.mul (9) (.k 1024)) (.v 15)
private noncomputable def fg73r150:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 3)
private noncomputable def fg73r151:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r152:FQ.R:=.le (.mul (3) (.k 1024)) (.v 14)
private noncomputable def fg73r153:FQ.R:=.le (.mul (6) (.k 1024)) (.v 16)
private noncomputable def fg73r154:FQ.R:=.le (.mul (6) (.k 1024)) (.v 13)
private noncomputable def fg73r155:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fg73r156:FQ.R:=.le (.k 1) (.add (.v 3) (.v 0))
private noncomputable def fg73r157:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def fg73r158:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fg73r159:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r160:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r161:FQ.R:=.le (.add (.mul (2) (.v 12)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fg73r162:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def fg73r163:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r164:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fg73r165:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 15)
private noncomputable def fg73r166:FQ.R:=.le (.mul (5) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r167:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r168:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r169:FQ.R:=.le (.v 17) (.k 1024)
private noncomputable def fg73r170:FQ.R:=.le (.neg (.k 1024)) (.v 14)
private noncomputable def fg73r171:FQ.R:=.le (.mul (-5) (.k 1024)) (.v 15)
private noncomputable def fg73r172:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 16)
private noncomputable def fg73r173:FQ.R:=.le (.sub (.v 17) (.k 1024)) (.v 13)
private noncomputable def fg73r174:FQ.R:=.le (.mul (2) (.k 1024)) (.v 15)
private noncomputable def fg73r175:FQ.R:=.le (.v 17) (.mul (2) (.k 1024))
private noncomputable def fg73r176:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 1024))) (.v 14)
private noncomputable def fg73r177:FQ.R:=.le (.add (.k 169) (.k 1)) (.v 3)
private noncomputable def fg73r178:FQ.R:=.le (.v 17) (.mul (3) (.k 1024))
private noncomputable def fg73r179:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 255))
private noncomputable def fg73r180:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 12)) (.k 1024))
private noncomputable def fg73r181:FQ.R:=.le (.mul (4) (.k 1024)) (.v 13)
private noncomputable def fg73r182:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r183:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def fg73r184:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 12)) (.v 17)) (.v 4))
private noncomputable def fg73r185:FQ.R:=.le (.mul (-9) (.k 1024)) (.v 15)
private noncomputable def fg73r186:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 460))
private noncomputable def fg73r187:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fg73r188:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 1024))
private noncomputable def fg73r189:FQ.R:=.le (.mul (2) (.add (.k 460) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r190:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 16)
private noncomputable def fg73r191:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 1024))
private noncomputable def fg73r192:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 1024))
private noncomputable def fg73r193:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 11))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r194:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r195:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def fg73r196:FQ.R:=.eq (.v 12) (.k 1024)
private noncomputable def fg73r197:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 16)
private noncomputable def fg73r198:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def fg73r199:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def fg73r200:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def fg73r201:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r202:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r203:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fg73r204:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 15)
private noncomputable def fg73r205:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r206:FQ.R:=.le (.mul (8) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r207:FQ.R:=.eq (.v 8) (.v 12)
private noncomputable def fg73r208:FQ.R:=.eq (.v 12) (.mul (2) (.k 1024))
private noncomputable def fg73r209:FQ.R:=.le (.mul (2) (.v 12)) (.mul (3) (.v 8))
private noncomputable def fg73r210:FQ.R:=.eq (.v 12) (.mul (3) (.k 1024))
private noncomputable def fg73r211:FQ.R:=.le (.mul (4) (.k 1024)) (.v 8)
private noncomputable def fg73r212:FQ.R:=.le (.mul (4) (.k 1024)) (.v 12)
private noncomputable def fg73r213:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r214:FQ.R:=.le (.v 18) (.k 1024)
private noncomputable def fg73r215:FQ.R:=.le (.sub (.v 18) (.k 1024)) (.v 13)
private noncomputable def fg73r216:FQ.R:=.le (.v 18) (.mul (2) (.k 1024))
private noncomputable def fg73r217:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 1024))) (.v 14)
private noncomputable def fg73r218:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 18)
private noncomputable def fg73r219:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r220:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 11))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r221:FQ.R:=.le (.v 18) (.mul (3) (.k 1024))
private noncomputable def fg73r222:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fg73r223:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r224:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def fg73r225:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def fg73r226:FQ.R:=.le (.mul (2) (.k 1024)) (.v 12)
private noncomputable def fg73r227:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def fg73r228:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def fg73r229:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r230:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r231:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 17))) (.v 15)
private noncomputable def fg73r232:FQ.R:=.le (.sub (.v 19) (.k 1024)) (.v 13)
private noncomputable def fg73r233:FQ.R:=.le (.sub (.v 19) (.mul (2) (.k 1024))) (.v 14)
private noncomputable def fg73r234:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (2) (.v 19))) (.v 16)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩,⟨[fg73r4,fg73r3],[1,1]⟩,⟨[fg73r2,fg73r5],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r6,fg73r7,fg73r8],[1,1,4]⟩,⟨[fg73r6,fg73r9,fg73r8],[1,1,4]⟩,⟨[fg73r6,fg73r10,fg73r8],[1,1,4]⟩,⟨[fg73r0,fg73r11,fg73r12],[1,1,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r13,fg73r14],[1,1]⟩,⟨[fg73r15,fg73r16],[1,1]⟩,⟨[fg73r17,fg73r18],[1,-1]⟩,⟨[fg73r17,fg73r19],[1,1]⟩,⟨[fg73r20,fg73r17],[-1,1]⟩,⟨[fg73r20,fg73r18],[1,-1]⟩,⟨[fg73r20,fg73r19],[1,1]⟩,⟨[fg73r17,fg73r21],[1,1]⟩,⟨[fg73r22,fg73r21],[1,1]⟩,⟨[fg73r17,fg73r23],[1,1]⟩,⟨[fg73r22,fg73r23],[1,1]⟩,⟨[fg73r18,fg73r23],[1,1]⟩,⟨[fg73r17,fg73r24],[1,1]⟩,⟨[fg73r22,fg73r24],[1,1]⟩,⟨[fg73r18,fg73r24],[1,1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r25,fg73r26,fg73r27,fg73r28,fg73r29,fg73r30,fg73r31],[1,-1,-1,1,1,3,1]⟩,⟨[fg73r5,fg73r32,fg73r33,fg73r34,fg73r35,fg73r36],[1,1,1,2,-3,1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 6 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r37,fg73r38,fg73r39,fg73r40,fg73r41,fg73r42,fg73r43,fg73r5,fg73r44],[2,4,1,1,43,2,1,51,-1]⟩,⟨[fg73r45,fg73r46,fg73r47,fg73r48,fg73r49,fg73r50,fg73r51,fg73r52],[-2,6,2,8,1,1,2,16]⟩,⟨[fg73r53,fg73r54,fg73r28,fg73r55,fg73r39,fg73r56,fg73r47,fg73r57,fg73r58],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r5,fg73r59,fg73r60,fg73r61,fg73r39,fg73r62,fg73r63,fg73r64,fg73r65],[14,1,6,1,2,5,2,-1,2]⟩]
private theorem fg73k4:WidePrice73.allOkay73 8 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r66,fg73r67,fg73r68,fg73r69,fg73r70,fg73r71,fg73r72,fg73r5,fg73r73,fg73r74,fg73r42,fg73r75,fg73r76,fg73r77,fg73r78,fg73r79],[1,-29716005781816,34907200827392,48109766025216,34907200827392,90599800631443,12408760279040,92246872735744,2153724116992,10399800414208,20799600828416,4219240506964,375910196338,131839727744,4202920877618,53843102924800]⟩,⟨[fg73r66,fg73r67,fg73r68,fg73r69,fg73r70,fg73r71,fg73r72,fg73r5,fg73r73,fg73r74,fg73r42,fg73r75,fg73r76,fg73r77,fg73r80,fg73r79],[1,-29716005781816,34907200827392,48109766025216,34907200827392,90599800631443,12408760279040,92246872735744,2153724116992,10399800414208,20799600828416,4219240506964,375910196338,131839727744,4202920877618,53843102924800]⟩,⟨[fg73r66,fg73r81,fg73r70,fg73r71,fg73r72,fg73r42,fg73r69,fg73r82,fg73r83,fg73r84,fg73r85,fg73r86,fg73r87,fg73r80,fg73r88,fg73r79,fg73r89],[3,186310066946048,80219757944832,271799401894329,37226280837120,85531940503552,87242678149120,74848378478592,20489977565184,2153724116992,12657721520892,1127730589014,395519183232,12608762632854,186310066946048,141039331209216,-43824245506282]⟩,⟨[fg73r66,fg73r84,fg73r81,fg73r70,fg73r71,fg73r72,fg73r42,fg73r69,fg73r82,fg73r83,fg73r85,fg73r86,fg73r90,fg73r91,fg73r88,fg73r79,fg73r92],[3,2153724116992,186310066946048,80219757944832,271799401894329,37226280837120,85531940503552,87242678149120,74848378478592,20489977565184,12657721520892,1127730589014,395519183232,12608762632854,186310066946048,141039331209216,43824245506282]⟩,⟨[fg73r66,fg73r88,fg73r93,fg73r71,fg73r72,fg73r5,fg73r94,fg73r73,fg73r95,fg73r96,fg73r85,fg73r97,fg73r98,fg73r99,fg73r100,fg73r79,fg73r101],[3,353772503040000,209443204964352,271799401894329,37226280837120,421069916282880,117924167680000,6461172350976,29120234799104,31199401242624,12657721520892,1127730589014,395519183232,12608762632854,26405130395648,161529308774400,64969563873942]⟩,⟨[fg73r66,fg73r88,fg73r93,fg73r71,fg73r72,fg73r5,fg73r94,fg73r73,fg73r95,fg73r96,fg73r85,fg73r86,fg73r98,fg73r80,fg73r100,fg73r79,fg73r101],[3,353772503040000,209443204964352,271799401894329,37226280837120,421069916282880,117924167680000,6461172350976,29120234799104,31199401242624,12657721520892,1127730589014,395519183232,12608762632854,26405130395648,161529308774400,64969563873942]⟩,⟨[fg73r66,fg73r88,fg73r93,fg73r71,fg73r72,fg73r5,fg73r94,fg73r73,fg73r95,fg73r96,fg73r85,fg73r86,fg73r98,fg73r102,fg73r100,fg73r79,fg73r103],[3,353772503040000,209443204964352,271799401894329,37226280837120,421069916282880,117924167680000,6461172350976,29120234799104,31199401242624,12657721520892,1127730589014,395519183232,12608762632854,26405130395648,161529308774400,52360801241088]⟩]
private theorem fg73k5:WidePrice73.allOkay73 16 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r66,fg73r104,fg73r81,fg73r88,fg73r105,fg73r28,fg73r71,fg73r72,fg73r69,fg73r42,fg73r83,fg73r70,fg73r85,fg73r86,fg73r87,fg73r106,fg73r107,fg73r89],[1,2153724116992,109755579305984,36976574283776,10768620584960,24138580242432,90599800631443,12408760279040,46040392568832,32100187029504,53843102924800,24138580242432,4219240506964,375910196338,131839727744,4202920877618,25475869233152,-28966242615374]⟩,⟨[fg73r66,fg73r84,fg73r108,fg73r88,fg73r70,fg73r109,fg73r71,fg73r72,fg73r110,fg73r111,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r5,fg73r79,fg73r89],[3,2153724116992,273552745095168,273552745095168,80219757944832,1710737645568,271799401894329,37226280837120,273552745095168,57914166804480,37424189239296,12657721520892,1127730589014,395519183232,12608762632854,88953415794688,161529308774400,-112212431780074]⟩,⟨[fg73r66,fg73r112,fg73r69,fg73r42,fg73r5,fg73r71,fg73r72,fg73r81,fg73r28,fg73r111,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r108,fg73r79,fg73r89],[1,1076862058496,112539857387520,58308140728320,14712804524032,90599800631443,12408760279040,181632147456,26739919314944,24507400413184,34907200827392,4219240506964,375910196338,131839727744,4202920877618,10768620584960,53843102924800,-18197622030414]⟩,⟨[fg73r66,fg73r108,fg73r69,fg73r39,fg73r28,fg73r111,fg73r71,fg73r72,fg73r5,fg73r113,fg73r42,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r79,fg73r89],[1,10768620584960,112721489534976,48640424779776,26739919314944,24507400413184,90599800631443,12408760279040,14712804524032,1076862058496,58671405023232,34907200827392,4219240506964,375910196338,131839727744,4202920877618,53843102924800,-18197622030414]⟩,⟨[fg73r66,fg73r108,fg73r114,fg73r68,fg73r69,fg73r5,fg73r71,fg73r72,fg73r111,fg73r70,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r28,fg73r79,fg73r89],[1,10768620584960,1076862058496,13001139486720,69647007195136,14712804524032,90599800631443,12408760279040,21537241169920,2970159243264,31937041584128,4219240506964,375910196338,131839727744,4202920877618,32305861754880,53843102924800,-18197622030414]⟩,⟨[fg73r66,fg73r115,fg73r116,fg73r69,fg73r5,fg73r71,fg73r72,fg73r111,fg73r117,fg73r42,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r28,fg73r79,fg73r89],[125,48640424779776,85967332532224,10198952209489920,1692101828526080,11324975078930375,1551095034880000,3063425051648000,1119807232573440,2243612809379840,4363400103424000,527405063370500,46988774542250,16479965968000,525365109702250,4767839091056640,6730387865600000,-2274702753801750]⟩,⟨[fg73r66,fg73r118,fg73r69,fg73r68,fg73r5,fg73r71,fg73r72,fg73r111,fg73r108,fg73r70,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r28,fg73r79,fg73r89],[3,538431029248,208941021585408,28234797875200,44138413572096,271799401894329,37226280837120,64611723509760,21537241169920,8910477729792,95811124752384,12657721520892,1127730589014,395519183232,12608762632854,107686205849600,161529308774400,-54592866091242]⟩,⟨[fg73r66,fg73r119,fg73r69,fg73r5,fg73r108,fg73r68,fg73r71,fg73r72,fg73r111,fg73r42,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r28,fg73r79,fg73r89],[3,269215514624,230478262755328,44138413572096,10768620584960,15608034435072,271799401894329,37226280837120,73522201239552,25253526880256,104721602482176,12657721520892,1127730589014,395519183232,12608762632854,129223447019520,161529308774400,-54592866091242]⟩,⟨[fg73r66,fg73r120,fg73r111,fg73r39,fg73r42,fg73r71,fg73r72,fg73r28,fg73r113,fg73r5,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r69,fg73r79,fg73r89],[1,10768620584960,24507400413184,48640424779776,58671405023232,90599800631443,12408760279040,26739919314944,1076862058496,25481425108992,34907200827392,4219240506964,375910196338,131839727744,4202920877618,112721489534976,53843102924800,-18197622030414]⟩,⟨[fg73r66,fg73r120,fg73r114,fg73r42,fg73r5,fg73r28,fg73r71,fg73r72,fg73r39,fg73r70,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r69,fg73r79,fg73r89],[1,10768620584960,1076862058496,43074482339840,25481425108992,23769760071680,90599800631443,12408760279040,8536101683200,24507400413184,10399800414208,4219240506964,375910196338,131839727744,4202920877618,69647007195136,53843102924800,-18197622030414]⟩,⟨[fg73r66,fg73r115,fg73r116,fg73r28,fg73r42,fg73r5,fg73r71,fg73r72,fg73r39,fg73r70,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r69,fg73r79,fg73r89],[1,538431029248,538431029248,34538380656640,43074482339840,25481425108992,90599800631443,12408760279040,5843946536960,24507400413184,10399800414208,4219240506964,375910196338,131839727744,4202920877618,69647007195136,53843102924800,-18197622030414]⟩,⟨[fg73r66,fg73r118,fg73r5,fg73r42,fg73r28,fg73r71,fg73r72,fg73r39,fg73r120,fg73r70,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r69,fg73r79,fg73r89],[3,538431029248,65675654742016,129223447019520,71309280215040,271799401894329,37226280837120,36376925634560,21537241169920,73522201239552,31199401242624,12657721520892,1127730589014,395519183232,12608762632854,208941021585408,161529308774400,-54592866091242]⟩,⟨[fg73r66,fg73r119,fg73r120,fg73r5,fg73r42,fg73r68,fg73r71,fg73r72,fg73r111,fg73r28,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r69,fg73r79,fg73r89],[3,269215514624,10768620584960,54907034157056,25253526880256,15608034435072,271799401894329,37226280837120,73522201239552,129223447019520,104721602482176,12657721520892,1127730589014,395519183232,12608762632854,230478262755328,161529308774400,-54592866091242]⟩,⟨[fg73r66,fg73r121,fg73r111,fg73r42,fg73r68,fg73r122,fg73r71,fg73r72,fg73r69,fg73r5,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r79,fg73r89],[1,1076862058496,24507400413184,15596922683392,32124229607424,16152930877440,90599800631443,12408760279040,80415627780096,14712804524032,34907200827392,4219240506964,375910196338,131839727744,4202920877618,53843102924800,-18197622030414]⟩,⟨[fg73r66,fg73r108,fg73r5,fg73r42,fg73r28,fg73r71,fg73r72,fg73r113,fg73r69,fg73r111,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r39,fg73r79,fg73r89],[1,10768620584960,14712804524032,58671405023232,26739919314944,90599800631443,12408760279040,1076862058496,112721489534976,24507400413184,34907200827392,4219240506964,375910196338,131839727744,4202920877618,48640424779776,53843102924800,-18197622030414]⟩,⟨[fg73r66,fg73r108,fg73r114,fg73r69,fg73r5,fg73r39,fg73r71,fg73r72,fg73r96,fg73r70,fg73r28,fg73r42,fg73r85,fg73r86,fg73r87,fg73r106,fg73r79,fg73r89],[1,10768620584960,1076862058496,69647007195136,14712804524032,8536101683200,90599800631443,12408760279040,10399800414208,24507400413184,23769760071680,43074482339840,4219240506964,375910196338,131839727744,4202920877618,53843102924800,-18197622030414]⟩,⟨[fg73r66,fg73r123,fg73r116,fg73r42,fg73r28,fg73r71,fg73r72,fg73r69,fg73r5,fg73r81,fg73r111,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r79,fg73r89],[11,3230586175488,8614896467968,102958518763520,531048765333504,996597806945873,136496363069440,850268090204160,194146711519232,1997953622016,269581404545024,383979209101312,46411645576604,4135012159718,1450237005184,46232129653798,592274132172800,-200173842334554]⟩,⟨[fg73r66,fg73r118,fg73r70,fg73r5,fg73r28,fg73r71,fg73r72,fg73r69,fg73r108,fg73r68,fg73r111,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r79,fg73r89],[3,538431029248,8910477729792,44138413572096,107686205849600,271799401894329,37226280837120,208941021585408,21537241169920,28234797875200,64611723509760,95811124752384,12657721520892,1127730589014,395519183232,12608762632854,161529308774400,-54592866091242]⟩,⟨[fg73r66,fg73r119,fg73r108,fg73r28,fg73r42,fg73r71,fg73r72,fg73r69,fg73r5,fg73r68,fg73r111,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r79,fg73r89],[3,269215514624,10768620584960,129223447019520,25253526880256,271799401894329,37226280837120,230478262755328,44138413572096,15608034435072,73522201239552,104721602482176,12657721520892,1127730589014,395519183232,12608762632854,161529308774400,-54592866091242]⟩,⟨[fg73r66,fg73r108,fg73r113,fg73r39,fg73r5,fg73r71,fg73r72,fg73r111,fg73r28,fg73r42,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r69,fg73r79,fg73r89],[1,10768620584960,1076862058496,48640424779776,14712804524032,90599800631443,12408760279040,24507400413184,26739919314944,58671405023232,34907200827392,4219240506964,375910196338,131839727744,4202920877618,112721489534976,53843102924800,-18197622030414]⟩,⟨[fg73r66,fg73r108,fg73r114,fg73r39,fg73r96,fg73r71,fg73r72,fg73r70,fg73r69,fg73r5,fg73r28,fg73r42,fg73r85,fg73r86,fg73r87,fg73r106,fg73r79,fg73r89],[1,10768620584960,1076862058496,8536101683200,10399800414208,90599800631443,12408760279040,24507400413184,69647007195136,14712804524032,23769760071680,43074482339840,4219240506964,375910196338,131839727744,4202920877618,53843102924800,-18197622030414]⟩,⟨[fg73r66,fg73r124,fg73r116,fg73r81,fg73r28,fg73r71,fg73r72,fg73r69,fg73r5,fg73r111,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r42,fg73r79,fg73r89],[5,1615293087744,3769017204736,8984626176000,241385802424320,452999003157215,62043801395200,393093512724480,73564022620160,122537002065920,174536004136960,21096202534820,1879550981690,659198638720,21014604388090,60015361064960,269215514624000,-90988110152070]⟩,⟨[fg73r66,fg73r118,fg73r5,fg73r68,fg73r28,fg73r71,fg73r72,fg73r69,fg73r108,fg73r111,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r70,fg73r79,fg73r89],[3,538431029248,44138413572096,28234797875200,107686205849600,271799401894329,37226280837120,208941021585408,21537241169920,64611723509760,95811124752384,12657721520892,1127730589014,395519183232,12608762632854,8910477729792,161529308774400,-54592866091242]⟩,⟨[fg73r66,fg73r119,fg73r68,fg73r108,fg73r28,fg73r71,fg73r72,fg73r69,fg73r5,fg73r111,fg73r96,fg73r85,fg73r86,fg73r87,fg73r106,fg73r42,fg73r79,fg73r89],[3,269215514624,15608034435072,10768620584960,129223447019520,271799401894329,37226280837120,230478262755328,44138413572096,73522201239552,104721602482176,12657721520892,1127730589014,395519183232,12608762632854,25253526880256,161529308774400,-54592866091242]⟩,⟨[fg73r66,fg73r104,fg73r81,fg73r88,fg73r105,fg73r28,fg73r71,fg73r72,fg73r69,fg73r42,fg73r83,fg73r70,fg73r85,fg73r86,fg73r125,fg73r91,fg73r107,fg73r126],[1,2153724116992,109755579305984,36976574283776,10768620584960,24138580242432,90599800631443,12408760279040,46040392568832,32100187029504,53843102924800,24138580242432,4219240506964,375910196338,131839727744,4202920877618,25475869233152,-28966242615374]⟩,⟨[fg73r66,fg73r84,fg73r108,fg73r88,fg73r70,fg73r109,fg73r71,fg73r72,fg73r110,fg73r111,fg73r96,fg73r85,fg73r86,fg73r125,fg73r91,fg73r5,fg73r79,fg73r126],[3,2153724116992,273552745095168,273552745095168,80219757944832,1710737645568,271799401894329,37226280837120,273552745095168,57914166804480,37424189239296,12657721520892,1127730589014,395519183232,12608762632854,88953415794688,161529308774400,-112212431780074]⟩,⟨[fg73r66,fg73r112,fg73r69,fg73r42,fg73r5,fg73r71,fg73r72,fg73r81,fg73r28,fg73r111,fg73r96,fg73r85,fg73r86,fg73r125,fg73r91,fg73r108,fg73r79,fg73r126],[1,1076862058496,112539857387520,58308140728320,14712804524032,90599800631443,12408760279040,181632147456,26739919314944,24507400413184,34907200827392,4219240506964,375910196338,131839727744,4202920877618,10768620584960,53843102924800,-18197622030414]⟩,⟨[fg73r66,fg73r115,fg73r70,fg73r88,fg73r69,fg73r71,fg73r72,fg73r5,fg73r74,fg73r52,fg73r68,fg73r85,fg73r86,fg73r125,fg73r91,fg73r108,fg73r79,fg73r126],[1,1076862058496,37968176144384,16152930877440,26572524855296,90599800631443,12408760279040,52402976571392,10399800414208,6121950633984,31846225510400,4219240506964,375910196338,131839727744,4202920877618,32305861754880,53843102924800,-18197622030414]⟩,⟨[fg73r66,fg73r121,fg73r111,fg73r42,fg73r68,fg73r122,fg73r71,fg73r72,fg73r69,fg73r5,fg73r96,fg73r85,fg73r86,fg73r125,fg73r91,fg73r79,fg73r126],[1,1076862058496,24507400413184,15596922683392,32124229607424,16152930877440,90599800631443,12408760279040,80415627780096,14712804524032,34907200827392,4219240506964,375910196338,131839727744,4202920877618,53843102924800,-18197622030414]⟩,⟨[fg73r66,fg73r123,fg73r84,fg73r88,fg73r70,fg73r74,fg73r71,fg73r72,fg73r108,fg73r52,fg73r68,fg73r85,fg73r86,fg73r125,fg73r91,fg73r5,fg73r79,fg73r126],[25,22796062091264,2750326247424,1709704656844800,960576832537600,193987180417024,2264995015786075,310219006976000,1823684967301120,142789708736512,163842392161280,105481012674100,9397754908450,3295993193600,105073021940450,2011200482383872,1346077573120000,-441188919523230]⟩,⟨[fg73r66,fg73r124,fg73r69,fg73r88,fg73r70,fg73r52,fg73r71,fg73r72,fg73r108,fg73r74,fg73r68,fg73r85,fg73r86,fg73r125,fg73r91,fg73r5,fg73r79,fg73r126],[1,1076862058496,5035283685376,59227413217280,37968176144384,6121950633984,90599800631443,12408760279040,75380344094720,10399800414208,10308984340480,4219240506964,375910196338,131839727744,4202920877618,73940217741312,53843102924800,-18197622030414]⟩,⟨[fg73r127,fg73r5,fg73r128,fg73r129,fg73r130,fg73r71,fg73r72,fg73r109,fg73r73,fg73r95,fg73r96,fg73r97,fg73r131,fg73r132,fg73r133,fg73r79,fg73r134],[1,118652003131392,69814401654784,117924167680000,48109766025216,90599800631443,12408760279040,96219532050432,2153724116992,49014800826368,10399800414208,4219240506964,375910196338,131839727744,4202920877618,53843102924800,86781546863366]⟩]
private theorem fg73k6:WidePrice73.allOkay73 17 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r127,fg73r135,fg73r136,fg73r109,fg73r5,fg73r137,fg73r71,fg73r59,fg73r129,fg73r73,fg73r95,fg73r96,fg73r97,fg73r131,fg73r132,fg73r138,fg73r79,fg73r139],[1,16036588675072,193773708850,32073177350144,136728810364928,85850990329856,37752544185241,3627828396032,32073177350144,2153724116992,49014800826368,10399800414208,4219240506964,375910196338,131839727744,4202920877618,53843102924800,52847256446202]⟩,⟨[fg73r127,fg73r135,fg73r89,fg73r109,fg73r5,fg73r137,fg73r71,fg73r59,fg73r129,fg73r73,fg73r95,fg73r96,fg73r97,fg73r131,fg73r140,fg73r138,fg73r79,fg73r139],[1,16036588675072,589292892082,32073177350144,136728810364928,85850990329856,37752544185241,3627828396032,32073177350144,2153724116992,49014800826368,10399800414208,4219240506964,375910196338,131839727744,4202920877618,53843102924800,52847256446202]⟩,⟨[fg73r127,fg73r73,fg73r135,fg73r141,fg73r129,fg73r137,fg73r71,fg73r59,fg73r139,fg73r5,fg73r95,fg73r96,fg73r76,fg73r131,fg73r142,fg73r138,fg73r79,fg73r126],[1,2153724116992,16036588675072,32073177350144,64146354700288,85850990329856,37752544185241,3627828396032,52847256446202,136728810364928,49014800826368,10399800414208,4219240506964,375910196338,131839727744,4202920877618,53843102924800,193773708850]⟩,⟨[fg73r127,fg73r143,fg73r144,fg73r96,fg73r145,fg73r71,fg73r59,fg73r135,fg73r73,fg73r129,fg73r139,fg73r146,fg73r147,fg73r148,fg73r5,fg73r95,fg73r79,fg73r149],[1,2357171568328,85850990329856,10399800414208,375910196338,37752544185241,3627828396032,16036588675072,2153724116992,32073177350144,52847256446202,32073177350144,4219240506964,4202920877618,104655633014784,49014800826368,53843102924800,131839727744]⟩,⟨[fg73r127,fg73r150,fg73r143,fg73r109,fg73r5,fg73r145,fg73r71,fg73r72,fg73r129,fg73r73,fg73r95,fg73r96,fg73r139,fg73r147,fg73r148,fg73r144,fg73r79,fg73r149],[1,48109766025216,18393760243400,96219532050432,236576170811392,375910196338,37752544185241,12408760279040,48109766025216,2153724116992,49014800826368,10399800414208,52847256446202,4219240506964,4202920877618,69814401654784,53843102924800,131839727744]⟩,⟨[fg73r127,fg73r68,fg73r151,fg73r42,fg73r5,fg73r71,fg73r143,fg73r135,fg73r73,fg73r96,fg73r152,fg73r139,fg73r153,fg73r154,fg73r155,fg73r59,fg73r79,fg73r149],[1,117924167680000,49014800826368,47204731224064,8436100964352,37752544185241,-29716005781816,48109766025216,2153724116992,10399800414208,375910196338,52847256446202,4202920877618,4219240506964,96219532050432,35701005746176,53843102924800,131839727744]⟩,⟨[fg73r127,fg73r82,fg73r156,fg73r107,fg73r71,fg73r72,fg73r129,fg73r141,fg73r73,fg73r157,fg73r155,fg73r152,fg73r139,fg73r153,fg73r154,fg73r143,fg73r79,fg73r149],[1,69814401654784,215776569982976,10399800414208,37752544185241,12408760279040,263158500556800,145234332876800,2153724116992,69814401654784,167666803957760,375910196338,52847256446202,4202920877618,4219240506964,18393760243400,53843102924800,131839727744]⟩,⟨[fg73r127,fg73r143,fg73r68,fg73r146,fg73r71,fg73r72,fg73r5,fg73r73,fg73r96,fg73r152,fg73r139,fg73r153,fg73r154,fg73r158,fg73r129,fg73r159,fg73r79,fg73r149],[1,18393760243400,20799600828416,145234332876800,37752544185241,12408760279040,91341837934592,2153724116992,10399800414208,375910196338,52847256446202,4202920877618,4219240506964,48109766025216,48109766025216,49014800826368,53843102924800,131839727744]⟩,⟨[fg73r127,fg73r160,fg73r141,fg73r5,fg73r71,fg73r59,fg73r135,fg73r73,fg73r95,fg73r96,fg73r152,fg73r139,fg73r153,fg73r154,fg73r143,fg73r129,fg73r79,fg73r149],[1,85850990329856,32073177350144,136728810364928,37752544185241,3627828396032,16036588675072,2153724116992,49014800826368,10399800414208,375910196338,52847256446202,4202920877618,4219240506964,2357171568328,64146354700288,53843102924800,131839727744]⟩]
private theorem fg73k7:WidePrice73.allOkay73 17 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r127,fg73r136,fg73r161,fg73r129,fg73r135,fg73r42,fg73r71,fg73r59,fg73r5,fg73r162,fg73r73,fg73r74,fg73r52,fg73r97,fg73r131,fg73r132,fg73r133,fg73r79,fg73r134],[5,22879759321088,257552970989568,589620838400000,166033933705216,195517041426432,452999003157215,103990132310016,265725194084352,257552970989568,10768620584960,51999002071040,423586904694784,21096202534820,1879550981690,659198638720,21014604388090,269215514624000,250869659748126]⟩,⟨[fg73r127,fg73r163,fg73r164,fg73r141,fg73r129,fg73r137,fg73r71,fg73r72,fg73r162,fg73r139,fg73r5,fg73r95,fg73r96,fg73r97,fg73r131,fg73r142,fg73r138,fg73r79,fg73r92],[1,73954455429120,2153724116992,100526980284416,155097918660608,61199505186816,37752544185241,12408760279040,2153724116992,52847256446202,174118171418624,42553628475392,10399800414208,4219240506964,375910196338,131839727744,4202920877618,53843102924800,12131968862670]⟩,⟨[fg73r127,fg73r163,fg73r164,fg73r141,fg73r162,fg73r129,fg73r137,fg73r71,fg73r72,fg73r96,fg73r139,fg73r95,fg73r5,fg73r97,fg73r131,fg73r165,fg73r138,fg73r79,fg73r166],[1,73954455429120,2153724116992,100526980284416,2153724116992,155097918660608,61199505186816,37752544185241,12408760279040,10399800414208,52847256446202,42553628475392,174118171418624,4219240506964,375910196338,131839727744,4202920877618,53843102924800,11736449679438]⟩,⟨[fg73r127,fg73r163,fg73r164,fg73r141,fg73r162,fg73r129,fg73r137,fg73r71,fg73r72,fg73r95,fg73r139,fg73r5,fg73r96,fg73r97,fg73r131,fg73r140,fg73r138,fg73r79,fg73r167],[1,73954455429120,2153724116992,100526980284416,2153724116992,155097918660608,61199505186816,37752544185241,12408760279040,42553628475392,52847256446202,174118171418624,10399800414208,4219240506964,375910196338,131839727744,4202920877618,53843102924800,11736449679438]⟩,⟨[fg73r127,fg73r135,fg73r143,fg73r109,fg73r5,fg73r168,fg73r71,fg73r59,fg73r129,fg73r73,fg73r95,fg73r96,fg73r169,fg73r170,fg73r171,fg73r172,fg73r173,fg73r79,fg73r134],[1,16036588675072,2357171568328,32073177350144,50877820035072,42925495164928,90599800631443,3627828396032,117924167680000,2153724116992,49014800826368,10399800414208,38706254657964,375910196338,131839727744,4202920877618,4219240506964,53843102924800,118854724213510]⟩,⟨[fg73r127,fg73r135,fg73r143,fg73r109,fg73r5,fg73r168,fg73r71,fg73r59,fg73r129,fg73r73,fg73r95,fg73r96,fg73r174,fg73r175,fg73r134,fg73r148,fg73r176,fg73r79,fg73r147],[1,16036588675072,2357171568328,32073177350144,50877820035072,42925495164928,90599800631443,3627828396032,117924167680000,2153724116992,49014800826368,10399800414208,131839727744,42549584968590,118854724213510,4202920877618,375910196338,53843102924800,4219240506964]⟩,⟨[fg73r127,fg73r177,fg73r143,fg73r129,fg73r173,fg73r178,fg73r71,fg73r72,fg73r179,fg73r73,fg73r111,fg73r96,fg73r134,fg73r168,fg73r176,fg73r148,fg73r109,fg73r79,fg73r149],[1,48109766025216,18393760243400,333700737662976,4219240506964,138200335115578,90599800631443,12408760279040,215776569982976,2153724116992,24507400413184,34907200827392,518334686829318,142795485818880,375910196338,4202920877618,145234332876800,53843102924800,131839727744]⟩,⟨[fg73r127,fg73r135,fg73r143,fg73r5,fg73r146,fg73r168,fg73r71,fg73r59,fg73r129,fg73r73,fg73r96,fg73r152,fg73r139,fg73r153,fg73r154,fg73r180,fg73r82,fg73r79,fg73r149],[1,16036588675072,2357171568328,18804642684928,81087978176512,42925495164928,37752544185241,3627828396032,117924167680000,2153724116992,10399800414208,375910196338,52847256446202,4202920877618,4219240506964,42925495164928,49014800826368,53843102924800,131839727744]⟩,⟨[fg73r127,fg73r135,fg73r143,fg73r109,fg73r168,fg73r71,fg73r59,fg73r5,fg73r129,fg73r73,fg73r95,fg73r96,fg73r152,fg73r139,fg73r153,fg73r181,fg73r180,fg73r79,fg73r149],[1,16036588675072,2357171568328,32073177350144,42925495164928,37752544185241,3627828396032,50877820035072,117924167680000,2153724116992,49014800826368,10399800414208,375910196338,52847256446202,4202920877618,4219240506964,42925495164928,53843102924800,131839727744]⟩,⟨[fg73r127,fg73r182,fg73r42,fg73r96,fg73r162,fg73r183,fg73r129,fg73r71,fg73r59,fg73r135,fg73r134,fg73r184,fg73r73,fg73r76,fg73r131,fg73r185,fg73r138,fg73r79,fg73r126],[21,269590673416192,513897779085312,218395808698368,343103605784576,792537007054848,1683870514225152,1902595813260303,1337131832123392,12641783873536,1161488840308606,-1135640612839424,45228206456832,88604050646244,7894114123098,2768634282624,88261338429978,1130705161420800,246580365109658]⟩,⟨[fg73r127,fg73r186,fg73r184,fg73r129,fg73r42,fg73r187,fg73r71,fg73r59,fg73r73,fg73r134,fg73r183,fg73r162,fg73r96,fg73r97,fg73r131,fg73r91,fg73r172,fg73r79,fg73r188],[3,74768445284352,-199392849764352,313966899044352,71607999315968,35803999657984,271799401894329,191921817722880,6461172350976,240243930190098,114574049280000,49014800826368,31199401242624,12657721520892,1127730589014,395519183232,12608762632854,161529308774400,35000020303638]⟩,⟨[fg73r127,fg73r73,fg73r189,fg73r184,fg73r5,fg73r129,fg73r183,fg73r71,fg73r59,fg73r188,fg73r162,fg73r134,fg73r96,fg73r97,fg73r131,fg73r91,fg73r172,fg73r79],[3,6461172350976,14741553860608,-145686850277376,71607999315968,242358899728384,96672049451008,271799401894329,156117818064896,26049020389142,49014800826368,132831931216146,31199401242624,12657721520892,1127730589014,395519183232,12608762632854,161529308774400]⟩,⟨[fg73r127,fg73r59,fg73r184,fg73r42,fg73r183,fg73r5,fg73r71,fg73r129,fg73r73,fg73r134,fg73r162,fg73r74,fg73r96,fg73r76,fg73r170,fg73r106,fg73r190,fg73r79,fg73r191],[5,270024066015232,-257552970989568,29483107721216,166033933705216,99691260379136,452999003157215,423586904694784,10768620584960,250869659748126,91519037284352,14741553860608,37257448210432,21096202534820,1879550981690,659198638720,21014604388090,269215514624000,45871959625338]⟩,⟨[fg73r127,fg73r42,fg73r5,fg73r162,fg73r183,fg73r184,fg73r71,fg73r59,fg73r73,fg73r134,fg73r129,fg73r74,fg73r96,fg73r97,fg73r77,fg73r80,fg73r148,fg73r79,fg73r192],[5,29483107721216,99691260379136,91519037284352,166033933705216,-257552970989568,452999003157215,270024066015232,10768620584960,250869659748126,423586904694784,14741553860608,37257448210432,21096202534820,1879550981690,659198638720,21014604388090,269215514624000,45871959625338]⟩,⟨[fg73r127,fg73r193,fg73r162,fg73r109,fg73r194,fg73r195,fg73r196,fg73r72,fg73r129,fg73r139,fg73r184,fg73r83,fg73r76,fg73r131,fg73r165,fg73r197,fg73r95,fg73r107,fg73r198],[9,19383517052928,122359423246336,358231006535680,189775597871104,477221719171072,563786864711583,111678842511360,487178204684288,815398205682987,1406223319531520,484587926323200,37973164562676,3383191767042,1186557549696,37826287898562,67416174624768,229282823098368,-260696183538366]⟩,⟨[fg73r127,fg73r199,fg73r200,fg73r42,fg73r129,fg73r162,fg73r184,fg73r196,fg73r72,fg73r139,fg73r147,fg73r74,fg73r109,fg73r131,fg73r165,fg73r197,fg73r194,fg73r79,fg73r198],[3,3230586175488,101952868950016,190362448437248,149866765139968,69814401654784,64444329050112,15631025544501,37226280837120,271799401894329,12657721520892,31199401242624,25675988082688,1127730589014,395519183232,12608762632854,107155547095040,161529308774400,-54592866091242]⟩,⟨[fg73r127,fg73r154,fg73r200,fg73r42,fg73r129,fg73r162,fg73r184,fg73r196,fg73r72,fg73r139,fg73r74,fg73r109,fg73r199,fg73r131,fg73r165,fg73r197,fg73r194,fg73r79,fg73r198],[3,12657721520892,101952868950016,190362448437248,149866765139968,69814401654784,64444329050112,15631025544501,37226280837120,271799401894329,31199401242624,25675988082688,3230586175488,1127730589014,395519183232,12608762632854,107155547095040,161529308774400,-54592866091242]⟩,⟨[fg73r127,fg73r201,fg73r139,fg73r187,fg73r195,fg73r196,fg73r72,fg73r129,fg73r147,fg73r146,fg73r111,fg73r96,fg73r5,fg73r131,fg73r165,fg73r197,fg73r184,fg73r79,fg73r198],[1,1076862058496,90599800631443,13369959657472,45620023259136,5210341848167,12408760279040,115378626760704,4219240506964,166771574046720,24507400413184,34907200827392,1342844866560,375910196338,131839727744,4202920877618,112721489534976,53843102924800,-18197622030414]⟩,⟨[fg73r127,fg73r154,fg73r139,fg73r187,fg73r195,fg73r196,fg73r72,fg73r129,fg73r5,fg73r146,fg73r111,fg73r96,fg73r201,fg73r131,fg73r165,fg73r197,fg73r184,fg73r79,fg73r198],[1,4219240506964,90599800631443,13369959657472,45620023259136,5210341848167,12408760279040,115378626760704,1342844866560,166771574046720,24507400413184,34907200827392,1076862058496,375910196338,131839727744,4202920877618,112721489534976,53843102924800,-18197622030414]⟩,⟨[fg73r127,fg73r202,fg73r42,fg73r129,fg73r184,fg73r195,fg73r196,fg73r72,fg73r203,fg73r139,fg73r111,fg73r96,fg73r76,fg73r131,fg73r165,fg73r197,fg73r141,fg73r79,fg73r198],[3,6461172350976,68268444745728,191346657492992,676831120588800,263118913429504,187928954903861,37226280837120,144831481454592,271799401894329,73522201239552,104721602482176,12657721520892,1127730589014,395519183232,12608762632854,503971443376128,161529308774400,-86898727846122]⟩,⟨[fg73r127,fg73r202,fg73r129,fg73r139,fg73r203,fg73r184,fg73r196,fg73r72,fg73r42,fg73r195,fg73r111,fg73r96,fg73r76,fg73r131,fg73r165,fg73r197,fg73r141,fg73r79,fg73r198],[3,6461172350976,191346657492992,271799401894329,144831481454592,676831120588800,187928954903861,37226280837120,68268444745728,263118913429504,73522201239552,104721602482176,12657721520892,1127730589014,395519183232,12608762632854,503971443376128,161529308774400,-86898727846122]⟩,⟨[fg73r127,fg73r193,fg73r162,fg73r109,fg73r194,fg73r129,fg73r196,fg73r72,fg73r195,fg73r139,fg73r184,fg73r83,fg73r97,fg73r131,fg73r204,fg73r138,fg73r95,fg73r107,fg73r167],[9,19383517052928,122359423246336,358231006535680,189775597871104,487178204684288,563786864711583,111678842511360,477221719171072,815398205682987,1406223319531520,484587926323200,37973164562676,3383191767042,1186557549696,37826287898562,67416174624768,229282823098368,260696183538366]⟩,⟨[fg73r127,fg73r199,fg73r184,fg73r42,fg73r129,fg73r162,fg73r200,fg73r196,fg73r72,fg73r139,fg73r74,fg73r109,fg73r97,fg73r131,fg73r204,fg73r138,fg73r194,fg73r79,fg73r167],[3,3230586175488,64444329050112,190362448437248,149866765139968,69814401654784,101952868950016,15631025544501,37226280837120,271799401894329,31199401242624,25675988082688,12657721520892,1127730589014,395519183232,12608762632854,107155547095040,161529308774400,54592866091242]⟩,⟨[fg73r127,fg73r201,fg73r111,fg73r139,fg73r205,fg73r194,fg73r196,fg73r72,fg73r129,fg73r5,fg73r195,fg73r96,fg73r97,fg73r131,fg73r204,fg73r138,fg73r184,fg73r79,fg73r167],[1,1076862058496,24507400413184,90599800631443,14952974196736,41692893511680,5210341848167,12408760279040,128748586418176,14712804524032,2344115208192,34907200827392,4219240506964,375910196338,131839727744,4202920877618,-3736274960384,53843102924800,18197622030414]⟩,⟨[fg73r127,fg73r202,fg73r42,fg73r129,fg73r184,fg73r195,fg73r196,fg73r72,fg73r203,fg73r139,fg73r111,fg73r96,fg73r97,fg73r131,fg73r204,fg73r138,fg73r141,fg73r79,fg73r167],[3,6461172350976,68268444745728,191346657492992,676831120588800,263118913429504,187928954903861,37226280837120,144831481454592,271799401894329,73522201239552,104721602482176,12657721520892,1127730589014,395519183232,12608762632854,503971443376128,161529308774400,86898727846122]⟩,⟨[fg73r127,fg73r202,fg73r42,fg73r139,fg73r203,fg73r129,fg73r196,fg73r72,fg73r184,fg73r195,fg73r111,fg73r96,fg73r97,fg73r131,fg73r204,fg73r138,fg73r141,fg73r79,fg73r167],[3,6461172350976,68268444745728,271799401894329,144831481454592,191346657492992,187928954903861,37226280837120,676831120588800,263118913429504,73522201239552,104721602482176,12657721520892,1127730589014,395519183232,12608762632854,503971443376128,161529308774400,86898727846122]⟩,⟨[fg73r127,fg73r206,fg73r164,fg73r195,fg73r96,fg73r42,fg73r109,fg73r71,fg73r72,fg73r129,fg73r139,fg73r194,fg73r162,fg73r184,fg73r97,fg73r131,fg73r140,fg73r138,fg73r79],[3,35209349038314,6461172350976,55308578717696,31199401242624,50920257994752,43643421360128,87747732071115,37226280837120,292002751971328,184051669823214,98491258609664,49014800826368,123372107677696,12657721520892,1127730589014,395519183232,12608762632854,161529308774400]⟩,⟨[fg73r127,fg73r162,fg73r184,fg73r183,fg73r207,fg73r194,fg73r195,fg73r59,fg73r129,fg73r74,fg73r73,fg73r5,fg73r96,fg73r97,fg73r131,fg73r106,fg73r190,fg73r79,fg73r208],[7,134023273742336,-91897942395016,104006020236356,-634198604420101,116648243862460,48710450527892,121150718519432,672752702995752,29483107721216,15076068818944,390554116888440,43315495178240,29534683548748,2631371374366,922878094208,29420446143326,376901720473600,-642905496198287]⟩,⟨[fg73r127,fg73r162,fg73r209,fg73r183,fg73r194,fg73r195,fg73r184,fg73r59,fg73r129,fg73r74,fg73r73,fg73r5,fg73r96,fg73r97,fg73r131,fg73r106,fg73r190,fg73r79,fg73r210],[21,402069821227008,634198604420101,312018060709068,349944731587380,146131351583676,-275693827185048,363452155558296,2018258108987256,88449323163648,45228206456832,1171662350665320,129946485534720,88604050646244,7894114123098,2768634282624,88261338429978,1130705161420800,-1294517884174760]⟩,⟨[fg73r127,fg73r162,fg73r184,fg73r183,fg73r194,fg73r211,fg73r195,fg73r59,fg73r129,fg73r74,fg73r73,fg73r5,fg73r96,fg73r97,fg73r131,fg73r106,fg73r190,fg73r79,fg73r212],[7,134023273742336,-91897942395016,104006020236356,116648243862460,634198604420101,48710450527892,121150718519432,672752702995752,29483107721216,15076068818944,390554116888440,43315495178240,29534683548748,2631371374366,922878094208,29420446143326,376901720473600,8706891778186]⟩]
private theorem fg73k8:WidePrice73.allOkay73 18 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r127,fg73r143,fg73r5,fg73r135,fg73r42,fg73r213,fg73r71,fg73r59,fg73r129,fg73r162,fg73r73,fg73r74,fg73r52,fg73r214,fg73r170,fg73r171,fg73r172,fg73r215,fg73r79,fg73r134],[5,183487838501352,265725194084352,166033933705216,195517041426432,64388242747392,452999003157215,103990132310016,589620838400000,257552970989568,10768620584960,51999002071040,423586904694784,43292040212572,1879550981690,659198638720,21014604388090,21096202534820,269215514624000,250869659748126]⟩,⟨[fg73r127,fg73r143,fg73r5,fg73r135,fg73r42,fg73r213,fg73r71,fg73r59,fg73r129,fg73r162,fg73r73,fg73r74,fg73r52,fg73r174,fg73r216,fg73r134,fg73r148,fg73r217,fg73r79,fg73r147],[5,183487838501352,265725194084352,166033933705216,195517041426432,64388242747392,452999003157215,103990132310016,589620838400000,257552970989568,10768620584960,51999002071040,423586904694784,659198638720,62508691765702,250869659748126,21014604388090,1879550981690,269215514624000,21096202534820]⟩,⟨[fg73r127,fg73r143,fg73r5,fg73r135,fg73r42,fg73r178,fg73r71,fg73r59,fg73r129,fg73r218,fg73r73,fg73r74,fg73r52,fg73r134,fg73r219,fg73r176,fg73r148,fg73r173,fg73r79,fg73r149],[5,183487838501352,265725194084352,166033933705216,195517041426432,41412489230882,452999003157215,103990132310016,589620838400000,257552970989568,10768620584960,51999002071040,423586904694784,250869659748126,64388242747392,1879550981690,21014604388090,21096202534820,269215514624000,659198638720]⟩,⟨[fg73r127,fg73r220,fg73r143,fg73r129,fg73r179,fg73r215,fg73r221,fg73r71,fg73r72,fg73r109,fg73r162,fg73r177,fg73r134,fg73r222,fg73r217,fg73r148,fg73r96,fg73r82,fg73r79,fg73r149],[1,2153724116992,61468242583240,458616736448512,351461189353472,4219240506964,184505403630906,90599800631443,12408760279040,134465712291840,10768620584960,177333213044736,703554960890630,189100554334208,375910196338,4202920877618,1784903946240,12401490837504,53843102924800,131839727744]⟩,⟨[fg73r127,fg73r143,fg73r5,fg73r135,fg73r223,fg73r213,fg73r71,fg73r59,fg73r129,fg73r162,fg73r73,fg73r74,fg73r96,fg73r68,fg73r139,fg73r153,fg73r217,fg73r215,fg73r79,fg73r149],[3,43832720331400,258825090604728,66490368838424,57299857418540,13785452109906,223541249434971,29264088001304,245422403535012,55141808439624,6461172350976,9190511419884,22008889822740,108350099504988,48258152459358,12608762632854,1127730589014,12657721520892,161529308774400,395519183232]⟩,⟨[fg73r127,fg73r135,fg73r143,fg73r5,fg73r168,fg73r129,fg73r59,fg73r139,fg73r73,fg73r95,fg73r96,fg73r224,fg73r223,fg73r176,fg73r225,fg73r173,fg73r222,fg73r159,fg73r79,fg73r226],[3,48109766025216,7071514704984,147545072451244,39002977375614,267729746297512,10883485188096,271799401894329,6461172350976,61001645736616,31199401242624,12608762632854,91131144396460,1127730589014,395519183232,12657721520892,1186557549696,86042756742488,161529308774400,274015772256963]⟩]
private theorem fg73k9:WidePrice73.allOkay73 19 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r127,fg73r143,fg73r5,fg73r135,fg73r42,fg73r213,fg73r162,fg73r59,fg73r129,fg73r139,fg73r73,fg73r74,fg73r52,fg73r227,fg73r170,fg73r228,fg73r76,fg73r215,fg73r229,fg73r79,fg73r226],[5,183487838501352,265725194084352,166033933705216,195517041426432,62410646831232,257552970989568,103990132310016,589620838400000,452999003157215,10768620584960,51999002071040,423586904694784,21014604388090,1879550981690,659198638720,714764479768,20381438055052,1977595916160,269215514624000,703868662905341]⟩,⟨[fg73r127,fg73r139,fg73r143,fg73r168,fg73r42,fg73r230,fg73r135,fg73r59,fg73r74,fg73r129,fg73r5,fg73r52,fg73r231,fg73r73,fg73r176,fg73r232,fg73r233,fg73r234,fg73r218,fg73r79,fg73r226],[1,90599800631443,36104581309080,741232988988,37027955916120,12655278652782,32910293545448,20501533266408,10399800414208,117924167680000,52552052425680,82048942178600,131839727744,2153724116992,345713805756,4219240506964,30196390582,4202920877618,50621114611128,53843102924800,141959705363449]⟩,⟨[fg73r127,fg73r139,fg73r143,fg73r168,fg73r223,fg73r230,fg73r135,fg73r59,fg73r74,fg73r129,fg73r5,fg73r96,fg73r224,fg73r73,fg73r232,fg73r68,fg73r228,fg73r233,fg73r218,fg73r79,fg73r226],[3,271799401894329,46996873797256,25217525265708,51762588853292,14972009659602,68072445571352,30846164734232,16309856718060,298230569165820,203643809874528,14889544524564,12608762632854,6461172350976,12657721520892,55541933874180,395519183232,1127730589014,59888038638408,161529308774400,333903810895371]⟩]
private theorem fg73k10:WidePrice73.allOkay73 20 fg73c10=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G1024Psi73psizx1207a0n0R:JRulesB72 .z .psi 1024 ⟨152765399040000,140356638760960,-145234332876800,29716005781816,88208161898184,-117924167680000,-18393760243400,0,90599800631443,0,2153724116992,10399800414208,-52847256446202,0,4219240506964,375910196338,131839727744⟩ 4202920877618 0:=by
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
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k5 0 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x2 z0x3 d0x3 bzero
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k5 1 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x2 z0x3 d0x4 bzero
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 0 ζ d1x1 hz.hw ez az h.q.hr h.q.hc h.bi erz h.q.hv.1 bone ezr h.q.hL h.q.hX z0x1 d0x1 d1x0 z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 1 ζ rb h.limit ez ezr h.q.hv.2 h.q.hc h.bi d1x1 d1x0 ut h.q.hL h.q.hX z0x1 d0x1 h.q.hi bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 2 ζ d1x3 erz h.q.hv.1 h.q.hi h.q.hc h.bi hz.hw h.q.hr d1x0 ut h.q.hL h.q.hX z0x1 d0x1 h.limit bzero z0x0
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d2x0 d1x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d1x0)
      ·exact False.elim (WidePrice73.f3 fg73k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 3 ζ h.limit erz h.q.he.1 h.q.hr d1x0 h.q.hc h.bi h.q.hi d3x0 h.q.hv.1 ut h.q.hL h.q.hX z0x1 d0x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 4 ζ h.limit d3x1 re erz h.q.hi h.q.hc h.bi d1x0 ezr ut h.q.hL h.q.hX z0x1 d0x1 h.q.hr bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 5 ζ d1x3 d3x0 erz h.q.hi h.q.hc h.bi d1x0 h.q.ha h.q.hv.1 ut h.q.hL h.q.hX z0x1 d0x1 h.q.hr bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 6 ζ d3x0 erz re h.q.hi h.q.hc h.bi d1x0 h.limit ezr ut h.q.hL h.q.hX z0x1 d0x1 h.q.hr bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 7 ζ d3x0 erz h.q.hi h.limit re h.q.hc h.bi d1x0 h.q.hv.1 ut h.q.hL h.q.hX z0x1 d0x1 h.q.hr bzero z0x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d1x0)
      ·exact False.elim (WidePrice73.f3 fg73k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 8 ζ d2x0 d1x0 h.q.he.1 h.q.hv.1 h.q.hc h.bi h.q.hr d3x0 h.q.hi ut h.q.hL h.q.hX z0x1 d0x1 erz bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 9 ζ d2x0 d3x1 h.q.hv.1 h.q.hi h.q.hr h.q.hc h.bi h.q.he.1 ezr ut h.q.hL h.q.hX z0x1 d0x1 erz bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 10 ζ d1x3 d3x0 h.q.hr h.q.hv.1 h.q.hi h.q.hc h.bi h.q.he.1 ezr ut h.q.hL h.q.hX z0x1 d0x1 erz bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 11 ζ d3x0 h.q.hi h.q.hv.1 h.q.hr h.q.hc h.bi h.q.he.1 d2x0 ezr ut h.q.hL h.q.hX z0x1 d0x1 erz bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 12 ζ d3x0 d2x0 h.q.hi h.q.hv.1 re h.q.hc h.bi d1x0 h.q.hr ut h.q.hL h.q.hX z0x1 d0x1 erz bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 13 ζ d1x3 d1x0 h.q.hv.1 re d1x2 h.q.hc h.bi erz h.q.hi ut h.q.hL h.q.hX z0x1 d0x1 bzero z0x0
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (WidePrice73.f8 fg73k4 0 h.so hz.hw h.q.he.1 d2x0 h.q.hv.2 h.b0 az h.q.hv.1 z0x0)
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d2x0 d1x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d1x0)
      ·exact False.elim (WidePrice73.f3 fg73k2 1 d3x0 d1x1)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 14 ζ h.limit h.q.hi h.q.hv.1 h.q.hr h.q.hc h.bi d3x0 erz d1x0 ut h.q.hL h.q.hX z0x1 d0x1 h.q.he.1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 15 ζ h.limit d3x1 erz h.q.hi h.q.he.1 h.q.hc h.bi ut ezr h.q.hr h.q.hv.1 h.q.hL h.q.hX z0x1 d0x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 16 ζ d1x3 d3x0 h.q.hv.1 h.q.hr h.q.hc h.bi erz h.q.hi hz.hw d1x0 ut h.q.hL h.q.hX z0x1 d0x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 17 ζ d3x0 ezr h.q.hi h.q.hr h.q.hc h.bi erz h.limit re d1x0 ut h.q.hL h.q.hX z0x1 d0x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 18 ζ d3x0 h.limit h.q.hr h.q.hv.1 h.q.hc h.bi erz h.q.hi re d1x0 ut h.q.hL h.q.hX z0x1 d0x1 bzero z0x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (WidePrice73.f1 fg73k0 1 d1x0 d2x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 1 d2x0 d1x1)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 19 ζ h.limit d2x0 h.q.he.1 h.q.hi h.q.hc h.bi d1x0 h.q.hr h.q.hv.1 ut h.q.hL h.q.hX z0x1 d0x1 erz bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 20 ζ h.limit d2x1 h.q.he.1 ut h.q.hc h.bi ezr erz h.q.hi h.q.hr h.q.hv.1 h.q.hL h.q.hX z0x1 d0x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 21 ζ d1x3 d2x0 hz.hw h.q.hr h.q.hc h.bi erz h.q.hi d1x0 ut h.q.hL h.q.hX z0x1 d0x1 h.q.hv.1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 22 ζ d2x0 h.q.hi re h.q.hr h.q.hc h.bi erz h.limit d1x0 ut h.q.hL h.q.hX z0x1 d0x1 ezr bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 23 ζ d2x0 re h.limit h.q.hr h.q.hc h.bi erz h.q.hi d1x0 ut h.q.hL h.q.hX z0x1 d0x1 h.q.hv.1 bzero z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k5 2 ζ hz.hw ezr h.q.hc h.bi h.q.hv.1 erz um bone rb h.q.hL h.q.hX z0x1 d0x2 ez bzero z0x0
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 24 ζ d1x1 hz.hw ez az h.q.hr h.q.hc h.bi erz h.q.hv.1 bone ezr h.q.hL h.q.hX z0x1 d0x1 d1x0 z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 25 ζ rb h.limit ez ezr h.q.hv.2 h.q.hc h.bi d1x1 d1x0 ut h.q.hL h.q.hX z0x1 d0x1 h.q.hi bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 26 ζ d1x3 erz h.q.hv.1 h.q.hi h.q.hc h.bi hz.hw h.q.hr d1x0 ut h.q.hL h.q.hX z0x1 d0x1 h.limit bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 27 ζ d1x3 ezr ez erz h.q.hc h.bi h.q.hi h.pay.pole.1 un re h.q.hL h.q.hX z0x1 d0x1 h.limit bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 28 ζ d1x3 d1x0 h.q.hv.1 re d1x2 h.q.hc h.bi erz h.q.hi ut h.q.hL h.q.hX z0x1 d0x1 bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 29 ζ d1x3 rb ez ezr h.pay.pole.1 h.q.hc h.bi h.limit un re h.q.hL h.q.hX z0x1 d0x1 h.q.hi bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 30 ζ d1x3 erz ez ezr un h.q.hc h.bi h.limit h.pay.pole.1 re h.q.hL h.q.hX z0x1 d0x1 h.q.hi bzero z0x0
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k5 3 ζ rb hz.hw ezr h.q.hc h.bi h.q.hv.1 erz um bone h.q.hL h.q.hX z0x1 d0x1 ez bzero z0x0
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k5 4 ζ ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL d0x1 z0x1 d0x2 kz bzero z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k5 5 ζ ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL h.q.hX z0x1 d0x2 kz bzero z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k5 6 ζ ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL h.q.hX z0x1 d0x1 kz bzero d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k6 31 ζ h.q.hi d1x0 h.q.he.2 h.q.hK h.q.hc h.bi h.q.hv.2 h.pay.pos uv ut h.q.hL h.q.hX z0x1 d0x1 bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 0 ζ z0x0 d1x0 h.q.he.2 h.so h.q.hv.1 h.q.hc h.b0 h.q.hi av h.pay.pos h.pay.pole.1 un h.q.hL h.q.hX z0x1 d0x1 bzero hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 0 ζ h.so z0x0 h.q.hv.2 h.q.hi her h.q.hc h.b0 h.q.he.2 h.pay.pos uv ut h.q.hL h.q.hX z0x1 d0x2 bzero cm
   ·exact False.elim (WidePrice73.f3 fg73k2 2 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 3 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 4 z0x0 d0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 1 ζ h.so z0x0 h.q.hv.2 h.q.hi her h.q.hc h.b0 h.q.he.2 h.pay.pos uv ut h.q.hL h.q.hX z0x1 d0x2 bzero cm
   ·exact False.elim (WidePrice73.f3 fg73k2 5 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 7 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 8 d0x1 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 2 ζ h.pay.pos h.so ie h.q.he.2 her h.q.hc h.b0 cm h.q.hi uv ut d0x1 h.q.hX z0x2 d0x2 bzero d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 1 ζ hw h.pay.floor ie h.q.he.2 her h.q.hc h.bi av cm h.q.hi uv ut h.q.hL h.q.hX z0x2 d0x1 bzero d0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 9 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 10 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 11 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 2 ζ hw h.pay.floor ie av h.q.he.2 her h.q.hc h.bi ut cm uv h.q.hi h.q.hL h.q.hX z0x2 d0x1 bzero z0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 12 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 13 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 14 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 3 ζ hw h.pay.floor ie av h.q.he.2 her h.q.hc h.bi uv cm h.q.hi ut h.q.hL h.q.hX z0x1 d0x1 bzero z0x0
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
   have jlz : L<0 ∨ (2*1024≤L ∧ L<4*1024) ∨ 6*1024≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k9 0 ζ hk h.q.hi h.so h.q.hv.1 d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pos h.pay.pole.1 un d0x0 hX wax1 d0x1 lmu bzero hg
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 4 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 h.pay.pos uv ut d0x0 hX wax1 d0x1 lmu bzero hg
     ·have d3x0:=d1x0
      exact False.elim (WidePrice73.f2 fg73k1 0 d2x1 d0x0 hg)
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k9 1 ζ hk h.q.hi h.so h.q.hv.1 d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pos h.pay.pole.1 un wax3 d0x0 hg d0x3 xmu bzero wax1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 5 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 h.pay.pos uv ut wax3 d0x0 hg d0x3 xmu bzero wax1
     ·have d3x0:=d1x0
      exact False.elim (WidePrice73.f2 fg73k1 1 d2x1 d0x0 hg)
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k9 2 ζ hk h.q.hi h.so h.q.hv.1 d0x0 h.q.hc h.b0 h.q.he.2 av h.pay.pos h.pay.pole.1 un hg d1x0 xmu d0x3 lmu bzero wax3
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      have d4x0:=d1x0
      rcases splitGap53 h.q.hp (by decide) (255) with d5x0|d5x0
      ·rcases step53 k (169) with d6x0|d6x0
       ·exact False.elim (WidePrice73.f8 fg73k4 1 hk d6x0 h.b0 h.q.hv.2 d2x0 d1x0 h.so h.q.hv.1)
       ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 6 ζ d6x0 hk h.q.he.2 lmu wax0 h.q.hc h.bi d5x0 h.pay.pos d7x0 ut hg d1x0 xmu d0x3 h.q.hv.2 bzero wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k9 3 ζ d7x1 hk h.q.he.2 d5x0 lmu wax0 h.q.hc h.bi h.q.hv.2 av d6x0 hg d1x0 xmu d0x3 ut um bzero wax3
      ·rcases step53 k (172) with d6x0|d6x0
       ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 3 ζ hk d5x0 ut wax2 h.q.hc h.b0 h.so h.pay.pos h.q.he.2 cm d7x0 wax1 d0x3 h.q.hi uv bzero wax3
        ·have vr:=hv d7x0
         exact False.elim (WidePrice73.f6 fg73k3 0 d7x3 hk d7x0 h.q.hi ie d6x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 4 ζ d6x0 hk h.q.hv.2 h.q.hi wax2 h.q.hc h.bi h.q.he.2 h.pay.pos uv ut cm wax1 d0x3 d5x0 bzero wax3
     ·have d3x0:=d1x0
      exact False.elim (WidePrice73.f2 fg73k1 2 d2x1 d0x0 hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k9 4 ζ hk h.q.hi h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pos h.pay.pole.1 ut re cm d0x2 xmu lmu bzero wax2
    ·have d2x0:=d1x0
     have d3x0:=d1x0
     rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
     ·rcases jlz with d5x0|⟨d5x0,d5x1⟩|d5x0
      ·exact False.elim (WidePrice73.f1 fg73k0 2 d5x0 wax0)
      ·exact False.elim (WidePrice73.f1 fg73k0 3 d5x1 wax0)
      ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 7 ζ h.so hk h.q.hi d4x0 d1x0 h.q.hc h.b0 h.q.he.2 h.pay.pos ut wax1 cm d0x2 d5x0 d6x0 um bzero wax2
       ·have d7x0:=d6x0
        have d7x1:=d6x1
        have d8x0:=d6x0
        have d8x1:=d6x1
        rcases step53 k (0) with d9x0|d9x0
        ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 5 ζ re d10x0 h.q.hv.1 h.q.hi h.q.hc hk h.so h.pay.pos ut wax1 cm d0x2 d5x0 d9x0 h.b0 bzero wax2
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 6 ζ um d10x4 d10x1 h.q.hc h.bi h.q.he.2 ie h.pay.pos d10x3 d9x0 wax1 cm d0x2 d5x0 hk bzero wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 7 ζ hk re d4x0 h.q.hc h.bi h.q.hi h.pay.pos ut wax1 cm d0x2 d5x0 d9x0 h.q.he.2 ue bzero wax2
     ·have vr:=hv d4x0
      rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 8 ζ h.so hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi h.q.he.2 h.pay.pos uv ut wax1 cm d0x2 wax0 d5x0 bzero wax2
      ·have d6x0:=d5x0
       have d6x1:=d5x1
       have d7x0:=d5x0
       have d7x1:=d5x1
       rcases jlz with d8x0|⟨d8x0,d8x1⟩|d8x0
       ·exact False.elim (WidePrice73.f1 fg73k0 2 d8x0 wax0)
       ·exact False.elim (WidePrice73.f1 fg73k0 3 d8x1 wax0)
       ·rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
        ·exact False.elim (WidePrice73.f2 fg73k1 3 vr h.q.he.2 d9x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 8 ζ d9x0 ie h.q.hi h.q.hc h.b0 h.so h.pay.pos uv ut wax1 cm d0x2 d8x0 hk h.q.he.2 bzero wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k10 0 ζ hk h.q.hi h.so h.q.hv.1 d0x0 av h.b0 h.q.he.2 cm h.pay.pos h.pay.pole.1 un y2 hX y hL lmu2 d1x0 bzero g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k10 1 ζ cm hk d1x0 h.q.hv.1 d0x0 h.so h.b0 h.pay.pole.1 h.q.he.2 h.q.hi un y h.pay.pos xmu lmu2 xmu2 y2 av bzero g0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k10 2 ζ cm hk d0x0 rv d1x0 h.so h.b0 h.pay.pole.1 h.q.he.2 h.q.hi ut y2 h.pay.pos lmu re y xmu av bzero g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k9 5 ζ h.so hk h.q.hi d0x0 h.q.he.2 h.b0 cm h.pay.pos uv ut y2 rv xmu2 y lmu2 d1x0 ue bzero g0x0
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
  ·have jlz : L<0 ∨ (2*1024≤L ∧ L<4*1024) ∨ 6*1024≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (WidePrice73.f8 fg73k4 2 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k4 3 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 9 ζ hw h.q.hv.1 ut av la h.q.he.2 h.q.hc h.b0 h.so hg high.eq h.pay.pos wax1 h.q.hX wax2 d0x2 bzero wax0
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (460) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 10 ζ d1x0 high.eq h.q.he.2 h.q.hv.1 h.q.ha h.q.hc h.b0 h.pay.pos hg la av ut h.q.hL h.q.hX wax1 d0x1 bzero wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 11 ζ h.pay.pos d1x0 high.eq h.q.hi h.q.he.2 la h.q.hc h.b0 wax0 av hg ut h.q.hL h.q.hX wax1 d0x1 bzero
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 12 ζ h.b0 high.eq h.q.hv.1 la h.q.hi h.q.hc h.q.he.2 h.pay.pos hg av h.pay.pole.1 ut wax1 wax2 wax3 d0x3 bzero wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 13 ζ h.q.hv.1 h.q.hi av la high.eq h.q.hc h.b0 h.pay.pos hg h.q.he.2 h.pay.pole.1 ut h.q.hL wax1 wax2 d0x2 bzero wax0
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 14 ζ d1x1 av h.q.hv.2 high.w2 lm g0x0 h.bi h.q.he.2 cm high.eq bone wax1 h.q.hX wax2 d0x2 uv d1x0 wax0
    ·rcases jlz with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (WidePrice73.f1 fg73k0 4 d2x0 wax1)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 15 ζ d1x3 d1x2 h.q.hv.1 h.q.he.2 av high.eq g0x0 h.bi cm d2x0 h.pay.pole.1 h.q.hv.2 h.q.hX wax2 d0x2 high.w2 bzero wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 16 ζ d2x0 d1x2 h.q.hv.1 h.q.he.2 av high.eq g0x0 h.bi cm h.pay.pole.1 h.q.hv.2 d1x3 h.q.hX wax2 d0x2 high.w2 bzero wax0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases jlz with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact False.elim (WidePrice73.f1 fg73k0 4 d3x0 wax1)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 17 ζ d1x3 cm h.q.ha lm g0x0 h.bi h.q.he.2 d3x0 d2x0 d1x0 ut h.q.hi h.q.hX wax2 d0x2 high.eq bzero wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 18 ζ d3x0 cm h.q.ha lm g0x0 h.bi h.q.he.2 h.q.hi d2x0 d1x0 ut d1x3 h.q.hX wax2 d0x2 high.eq bzero wax0
     ·exact False.elim (WidePrice73.f6 fg73k3 1 h.q.hi d1x2 high.w2 h.q.he.2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 19 ζ d1x3 h.q.hv.1 h.q.he.2 high.eq lm g0x0 h.bi d1x1 cm d1x0 ut wax1 h.q.hX wax2 d0x2 ie bzero wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 20 ζ d1x3 h.q.he.2 cm d1x1 high.eq g0x0 h.bi h.q.hv.1 lm d1x0 ut wax1 h.q.hX wax2 d0x2 ie bzero wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 21 ζ d1x1 av h.q.hv.2 high.w2 h.q.he.2 g0x0 h.bi lm cm high.eq bone h.q.hL h.q.hX y7 d0x1 uv d1x0 wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 22 ζ d1x3 high.eq h.q.hv.1 h.q.he.2 av d1x2 g0x0 h.bi cm h.pay.pole.1 h.q.hv.2 h.q.hL h.q.hX y7 d0x1 high.w2 bzero wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 23 ζ d1x3 d1x0 cm high.w5 high.w2 g0x0 h.bi h.q.he.2 h.q.hi lm ut h.q.hL h.q.hX y7 d0x1 high.eq bzero wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 24 ζ d1x3 h.q.hv.1 h.q.he.2 high.eq lm g0x0 h.bi d1x1 cm d1x0 ut h.q.hL h.q.hX y7 d0x1 ie bzero wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 25 ζ d1x3 h.q.hv.1 cm d1x1 h.q.he.2 g0x0 h.bi high.eq lm d1x0 ut h.q.hL h.q.hX y7 d0x1 ie bzero wax0
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 26 ζ ge8 h.pay.floor lm ut h.q.hv.1 h.q.hv.2 h.q.hc h.bi h.q.he.2 cm high.w2 av high.eq h.q.hL h.q.hX wax1 d0x1 bzero
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 27 ζ av high.eq la g0x1 high.w2 lm h.b0 h.q.he.2 h.pay.pole.1 h.pay.pos h.q.hi ut h.q.hL h.q.hX y y2 bzero g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 28 ζ av g0x1 la high.w2 lm high.eq h.b0 h.q.he.2 h.pay.pole.1 h.pay.pos h.q.hi ut h.q.hL h.q.hX y y2 bzero g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k8 29 ζ av high.eq la high.w2 g0x1 lm h.b0 h.q.he.2 h.pay.pole.1 h.pay.pos h.q.hi ut h.q.hL h.q.hX y y2 bzero g0x0
