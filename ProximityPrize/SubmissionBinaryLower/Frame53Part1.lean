import ProximityPrize.SubmissionBinaryLower.FarkasCore
-- certificate form after dadon's public ticket f742c3a6
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
noncomputable section
private noncomputable def r0:FQ.R:=FQ.R.le (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 22 (.v 0)) (.mul 9 (.v 1))) (.mul 10 (.v 2))) (.mul 9 (.v 3))) (.mul 14 (.v 4))) (.mul 12 (.v 5))) (.mul 69 (.v 7))) (.mul 30 (.v 8))) (.v 9)) (.mul 4 (.v 10))) (.mul 4 (.v 11))) (.k (-1))
private noncomputable def r1:FQ.R:=FQ.R.le (.k 0) (.sub (.v 7) (.v 8))
private noncomputable def r2:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 7)) (.v 14))
private noncomputable def r3:FQ.R:=FQ.R.le (.k 0) (.sub (.k 1) (.v 14))
private noncomputable def r4:FQ.R:=FQ.R.le (.k 0) (.v 11)
private noncomputable def r5:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 11))
private noncomputable def r6:FQ.R:=FQ.R.le (.k 0) (.add (.mul (-2) (.v 4)) (.v 5))
private noncomputable def r7:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 4))) (.v 5))
private noncomputable def r8:FQ.R:=FQ.R.le (.k 0) (.v 13)
private noncomputable def r9:FQ.R:=FQ.R.le (.k 0) (.v 3)
private noncomputable def r10:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.mul 2 (.v 4))) (.mul 3 (.v 5))) (.v 7))
private noncomputable def r11:FQ.R:=FQ.R.le (.k 0) (.v 6)
private noncomputable def r12:FQ.R:=FQ.R.le (.k 0) (.sub (.k 1) (.v 6))
private noncomputable def r13:FQ.R:=FQ.R.le (.k 0) (.sub (.v 3) (.v 6))
private noncomputable def r14:FQ.R:=FQ.R.le (.k 0) (.v 15)
private noncomputable def r15:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 13))) (.v 15))
private noncomputable def r16:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 15))
private noncomputable def r17:FQ.R:=FQ.R.le (.k 0) (.v 2)
private noncomputable def r18:FQ.R:=FQ.R.le (.k 0) (.v 9)
private noncomputable def r19:FQ.R:=FQ.R.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 12))
private noncomputable def r20:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 10))) (.v 14)) (.v 16))
private noncomputable def r21:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 12))) (.v 16))
private noncomputable def r22:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 5))
private noncomputable def r23:FQ.R:=FQ.R.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 10))) (.v 15))
private noncomputable def r24:FQ.R:=FQ.R.le (.k 0) (.add (.v 0) (.mul 2 (.v 7)))
private noncomputable def r25:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k 1) (.mul 2 (.v 4))) (.v 7))
private noncomputable def r26:FQ.R:=FQ.R.le (.k 0) (.add (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 10))) (.v 15))
private noncomputable def r27:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 2))) (.mul 3 (.v 3))) (.mul 6 (.v 4))) (.mul 2 (.v 5))) (.v 6)) (.mul 50 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def r28:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.neg (.v 0)) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.mul 2 (.v 17)))
private noncomputable def r29:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.mul 2 (.v 17)))
private noncomputable def r30:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 9 (.v 0)) (.v 1)) (.mul 10 (.v 2))) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.v 5)) (.mul 3 (.v 6))) (.mul 31 (.v 7))) (.mul 3 (.v 11)))
private noncomputable def r31:FQ.R:=FQ.R.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 17 (.v 0)) (.mul 22 (.v 2))) (.mul 5 (.v 3))) (.mul 6 (.v 4))) (.mul 5 (.v 6))) (.mul 58 (.v 7))) (.mul 8 (.v 8))) (.v 9)) (.mul 2 (.v 10))) (.mul 5 (.v 11)))
private noncomputable def r32:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.sub (.mul 7 (.v 0)) (.mul 2 (.v 1))) (.mul 5 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 6))) (.mul 24 (.v 7))) (.mul 8 (.v 8))) (.v 10))
private noncomputable def r33:FQ.R:=FQ.R.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 17 (.v 0)) (.v 1)) (.mul 20 (.v 2))) (.mul 5 (.v 3))) (.mul 10 (.v 4))) (.mul 3 (.v 5))) (.mul 3 (.v 6))) (.mul 56 (.v 7))) (.mul 8 (.v 8))) (.v 9)) (.mul 2 (.v 10))) (.mul 4 (.v 11)))
private noncomputable def r34:FQ.R:=FQ.R.le (.k 0) (.neg (.v 2))
private noncomputable def r35:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.v 1) (.mul 2 (.v 2))) (.v 5))
private noncomputable def r36:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.v 3) (.mul 3 (.v 7))) (.v 16))
private noncomputable def r37:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 14)) (.mul 4 (.v 15))) (.v 16))
private noncomputable def r38:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 4))) (.mul 3 (.v 5))) (.mul 2 (.v 7))) (.mul 2 (.v 15))) (.v 16))
private noncomputable def r39:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 15))) (.v 16))
private noncomputable def r40:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 14)) (.mul 4 (.v 15))) (.v 16))
private noncomputable def r41:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 1)) (.mul 2 (.v 7)))
private noncomputable def r42:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 1)) (.v 5)) (.mul 2 (.v 7))) (.mul 2 (.v 13))) (.mul 2 (.v 15)))
private noncomputable def r43:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 10))) (.v 15))
private noncomputable def r44:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.add (.sub (.v 3) (.v 5)) (.v 7)) (.mul 2 (.v 10))) (.mul 2 (.v 13))) (.v 15))
private noncomputable def r45:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 13))) (.mul 3 (.v 15)))
private noncomputable def r46:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.add (.sub (.v 3) (.v 5)) (.v 7)) (.mul 2 (.v 10))) (.mul 2 (.v 13))) (.v 15))
private noncomputable def r47:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 3)) (.v 5)) (.v 7)) (.mul 2 (.v 10))) (.mul 2 (.v 13))) (.v 15))
private noncomputable def r48:FQ.R:=FQ.R.le (.k 0) (.neg (.v 14))
private noncomputable def r49:FQ.R:=FQ.R.le (.k 0) (.neg (.v 13))
private noncomputable def r50:FQ.R:=FQ.R.le (.k 0) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def r51:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 13))
private noncomputable def r52:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-1)) (.mul 2 (.v 4))) (.v 5))
private noncomputable def r53:FQ.R:=FQ.R.le (.k 0) (.neg (.v 8))
private noncomputable def r54:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 3))
private noncomputable def r55:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.k (-1)) (.v 0)) (.mul 2 (.v 7))) (.v 15))
private noncomputable def r56:FQ.R:=FQ.R.le (.k 0) (.neg (.v 8))
private noncomputable def r57:FQ.R:=FQ.R.le (.k 0) (.neg (.v 15))
private noncomputable def r58:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.k (-1)) (.v 0)) (.mul 2 (.v 7))) (.v 15))
private noncomputable def r59:FQ.R:=FQ.R.le (.k 0) (.neg (.v 8))
private noncomputable def r60:FQ.R:=FQ.R.le (.k 0) (.neg (.v 3))
private noncomputable def r61:FQ.R:=FQ.R.le (.k 0) (.add (.k (-2)) (.v 3))
private noncomputable def r62:FQ.R:=FQ.R.le (.k 0) (.add (.k 1) (.v 0))
private noncomputable def r63:FQ.R:=FQ.R.le (.k 0) (.v 10)
private noncomputable def r64:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.v 3) (.v 7)) (.v 14)) (.v 15))
private noncomputable def r65:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-2)) (.v 3)) (.v 7)) (.v 14)) (.v 15))
private noncomputable def r66:FQ.R:=FQ.R.le (.k 0) (.neg (.v 2))
private noncomputable def r67:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 9)) (.v 10))
private noncomputable def r68:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 12)) (.v 13))
private noncomputable def r69:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 10))) (.mul 2 (.v 13)))
private noncomputable def r70:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 7))) (.mul 4 (.v 10))) (.mul 8 (.v 13))) (.mul 2 (.v 14))) (.v 15))
private noncomputable def r71:FQ.R:=FQ.R.le (.k 0) (.neg (.v 8))
private noncomputable def r72:FQ.R:=FQ.R.le (.k 0) (.sub (.v 3) (.v 15))
private noncomputable def r73:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.v 0) (.v 6)) (.v 15))
private noncomputable def r74:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 10))) (.mul 4 (.v 11)))
private noncomputable def r75:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.v 0) (.v 1)) (.v 5)) (.mul 4 (.v 11))) (.mul 2 (.v 13)))
private noncomputable def r76:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.sub (.neg (.v 1)) (.v 5)) (.mul 2 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def r77:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.sub (.neg (.v 1)) (.v 5)) (.mul 2 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def r78:FQ.R:=FQ.R.le (.k 0) (.neg (.v 13))
private noncomputable def r79:FQ.R:=FQ.R.le (.k 0) (.neg (.v 9))
private noncomputable def r80:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 10)) (.v 12))
private noncomputable def r81:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-8)) (.v 10)) (.v 12))
private noncomputable def r82:FQ.R:=FQ.R.le (.k 0) (.sub (.v 9) (.v 13))
private noncomputable def r83:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-4)) (.v 9)) (.v 13))
private noncomputable def r84:FQ.R:=FQ.R.le (.k 0) (.sub (.k (-2)) (.v 17))
private noncomputable def r85:FQ.R:=FQ.R.le (.k 0) (.v 17)
private noncomputable def r86:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.k (-4)) (.v 0)) (.mul 2 (.v 6)))
private noncomputable def r87:FQ.R:=FQ.R.le (.k 0) (.add (.v 0) (.mul 2 (.v 6)))
private noncomputable def r88:FQ.R:=FQ.R.le (.k 0) (.sub (.k (-2)) (.v 0))
private noncomputable def r89:FQ.R:=FQ.R.le (.k 0) (.v 0)
private noncomputable def r90:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 1)) (.v 5))
private noncomputable def r91:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-2)) (.v 1)) (.v 5))
private noncomputable def r92:FQ.R:=FQ.R.le (.k 0) (.neg (.v 7))
private noncomputable def r93:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 7))
private noncomputable def r94:FQ.R:=FQ.R.le (.k 0) (.neg (.v 8))
private noncomputable def r95:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 8))
private noncomputable def r96:FQ.R:=FQ.R.le (.k 0) (.sub (.k (-1)) (.v 4))
private noncomputable def r97:FQ.R:=FQ.R.le (.k 0) (.v 4)
private noncomputable def r98:FQ.R:=FQ.R.le (.k 0) (.sub (.k (-1)) (.v 5))
private noncomputable def r99:FQ.R:=FQ.R.le (.k 0) (.v 5)
private noncomputable def r100:FQ.R:=FQ.R.le (.k 0) (.sub (.k (-1)) (.v 10))
private noncomputable def r101:FQ.R:=FQ.R.le (.k 0) (.v 10)
private noncomputable def r102:FQ.R:=FQ.R.le (.k 0) (.sub (.mul 2 (.v 10)) (.v 17))
private noncomputable def r103:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-4)) (.mul 2 (.v 10))) (.v 17))
private noncomputable def r104:FQ.R:=FQ.R.le (.k 0) (.neg (.v 2))
private noncomputable def r105:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 2))
private noncomputable def r106:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.mul (-8) (.v 2)) (.v 10)) (.v 12))
private noncomputable def r107:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.k (-8)) (.mul 8 (.v 2))) (.v 10)) (.v 12))
private noncomputable def r108:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.k 4) (.v 3)) (.v 7)) (.v 14)) (.v 15))
private noncomputable def r109:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-6)) (.v 3)) (.v 7)) (.v 14)) (.v 15))
private noncomputable def r110:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.sub (.k (-8)) (.mul 6 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 12))) (.mul 6 (.v 13)))
private noncomputable def r111:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.mul 6 (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 12))) (.mul 6 (.v 13)))
private noncomputable def r112:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.k (-2)) (.mul 2 (.v 5))) (.v 17))
private noncomputable def r113:FQ.R:=FQ.R.le (.k 0) (.add (.mul 2 (.v 5)) (.v 17))
private noncomputable def r114:FQ.R:=FQ.R.le (.k 0) (.neg (.v 17))
private noncomputable def r115:FQ.R:=FQ.R.le (.k 0) (.add (.k (-2)) (.v 17))
private noncomputable def r116:FQ.R:=FQ.R.le (.k 0) (.sub (.v 4) (.v 5))
private noncomputable def r117:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-1)) (.v 4)) (.v 5))
private noncomputable def r118:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 3)) (.v 6))
private noncomputable def r119:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-2)) (.v 3)) (.v 6))
private noncomputable def r120:FQ.R:=FQ.R.le (.k 0) (.neg (.v 3))
private noncomputable def r121:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 3))
private noncomputable def r122:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.mul (-4) (.v 5)) (.v 9)) (.v 13))
private noncomputable def r123:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.k (-4)) (.mul 4 (.v 5))) (.v 9)) (.v 13))
private noncomputable def r124:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.k 2) (.v 3)) (.v 7)) (.v 14)) (.v 15))
private noncomputable def r125:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-4)) (.v 3)) (.v 7)) (.v 14)) (.v 15))
private noncomputable def r126:FQ.R:=FQ.R.le (.k 0) (.neg (.v 4))
private noncomputable def r127:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 4))
private noncomputable def r128:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.k (-8)) (.mul 8 (.v 7))) (.v 10)) (.v 12))
private noncomputable def r129:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.mul 8 (.v 7)) (.v 10)) (.v 12))
private noncomputable def r130:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.k 6) (.v 3)) (.v 7)) (.v 14)) (.v 15))
private noncomputable def r131:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-8)) (.v 3)) (.v 7)) (.v 14)) (.v 15))
private noncomputable def r132:FQ.R:=FQ.R.le (.k 0) (.sub (.mul (-2) (.v 10)) (.v 17))
private noncomputable def r133:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k (-4)) (.mul 2 (.v 10))) (.v 17))
private noncomputable def r134:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 7)) (.v 8))
private noncomputable def r135:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-1)) (.v 7)) (.v 8))
private noncomputable def r136:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.k (-2)) (.mul 2 (.v 8))) (.v 17))
private noncomputable def r137:FQ.R:=FQ.R.le (.k 0) (.add (.mul 2 (.v 8)) (.v 17))
private noncomputable def r138:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 4)) (.v 8))
private noncomputable def r139:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-1)) (.v 4)) (.v 8))
private noncomputable def r140:FQ.R:=FQ.R.le (.k 0) (.sub (.neg (.v 0)) (.mul 2 (.v 8)))
private noncomputable def r141:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k (-2)) (.v 0)) (.mul 2 (.v 8)))
private noncomputable def r142:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-8)) (.v 10)) (.v 12))
private noncomputable def r143:FQ.R:=FQ.R.le (.k 0) (.sub (.v 10) (.v 12))
private noncomputable def r144:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.mul (-4) (.v 2)) (.mul 2 (.v 10))) (.mul 4 (.v 12))) (.v 17))
private noncomputable def r145:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.add (.k (-4)) (.mul 4 (.v 2))) (.mul 2 (.v 10))) (.mul 4 (.v 12))) (.v 17))
private noncomputable def r146:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.sub (.k (-4)) (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 10)))
private noncomputable def r147:FQ.R:=FQ.R.le (.k 0) (.add (.add (.v 0) (.mul 2 (.v 6))) (.mul 4 (.v 10)))
private noncomputable def r148:FQ.R:=FQ.R.le (.k 0) (.sub (.mul 2 (.v 9)) (.mul 2 (.v 13)))
private noncomputable def r149:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-8)) (.mul 2 (.v 9))) (.mul 2 (.v 13)))
private noncomputable def r150:FQ.R:=FQ.R.le (.k 0) (.add (.mul (-9) (.v 10)) (.v 12))
private noncomputable def r151:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-8)) (.mul 9 (.v 10))) (.v 12))
private noncomputable def r152:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.mul (-4) (.v 8)) (.mul 2 (.v 10))) (.v 17))
private noncomputable def r153:FQ.R:=FQ.R.le (.k 0) (.add (.add (.add (.k (-4)) (.mul 4 (.v 8))) (.mul 2 (.v 10))) (.v 17))
private noncomputable abbrev C0:List FQ.C:=[⟨[r2,r9,r10,r25,r48,r98],[2,1,1,1,2,3]⟩,⟨[r14,r15,r49,r98],[1,1,4,2]⟩,⟨[r2,r3,r4,r7,r10,r14,r16,r28,r84,r98],[4,4,4,2,2,1,1,1,2,4]⟩,⟨[r0,r1,r5,r9,r10,r16,r18,r22,r23,r25,r29,r85,r98,r104],[1,30,80,103,54,1,1,9,1,61,21,42,165,28]⟩,⟨[r66,r105],[1,1]⟩,⟨[r0,r5,r10,r16,r18,r22,r23,r25,r29,r53,r67,r85,r98,r105],[4,84,40,63,240,36,63,68,25,120,236,50,132,124]⟩,⟨[r0,r5,r7,r10,r16,r18,r22,r23,r29,r51,r53,r68,r80,r85,r98,r105],[6,92,136,94,103,6,54,103,29,388,180,388,388,58,164,220]⟩,⟨[r0,r5,r9,r18,r21,r22,r25,r29,r36,r51,r53,r68,r81,r85,r98,r105],[3,252,13,3,146,27,21,66,146,572,90,572,12,132,9,488]⟩,⟨[r0,r2,r3,r4,r9,r15,r19,r21,r22,r23,r25,r37,r53,r68,r81,r82,r98],[12,146,127,48,86,87,264,19,108,11,84,19,360,336,4,12,210]⟩,⟨[r0,r2,r3,r4,r7,r9,r15,r16,r18,r19,r22,r23,r53,r68,r110],[3,5,5,12,21,11,6,2,63,64,27,8,90,84,10]⟩,⟨[r18,r78,r83],[1,1,1]⟩,⟨[r0,r2,r4,r7,r9,r15,r16,r19,r21,r22,r37,r53,r68,r79,r98,r111],[1,7,4,7,9,10,18,4,7,9,7,30,28,11,16,2]⟩,⟨[r0,r5,r9,r11,r15,r16,r19,r21,r22,r25,r29,r30,r33,r38,r53,r68,r81,r85],[78,208,214,270,81,79,160,80,612,52,43,12,78,80,1716,324,156,86]⟩,⟨[r4,r5,r7,r10,r54,r98],[1,1,1,1,1,2]⟩,⟨[r0,r1,r5,r7,r10,r18,r22,r23,r29,r55,r67,r85,r98,r105],[3,90,76,38,17,167,27,44,22,44,164,44,22,80]⟩,⟨[r0,r1,r5,r7,r9,r15,r18,r21,r22,r26,r29,r36,r51,r68,r85,r105],[3,90,252,21,32,6,3,121,27,6,66,121,460,484,132,400]⟩,⟨[r0,r2,r4,r5,r9,r15,r18,r21,r22,r23,r25,r37,r55,r68,r71,r98],[1,7,9,5,7,7,1,7,9,1,7,7,22,28,30,17]⟩,⟨[r0,r1,r2,r5,r18,r21,r22,r23,r25,r29,r37,r51,r52,r68,r72,r85,r98,r105],[2,60,25,168,2,25,18,2,167,44,25,100,153,100,102,88,159,44]⟩,⟨[r0,r1,r2,r4,r7,r10,r13,r15,r18,r21,r22,r23,r25,r37,r68,r73,r98],[1,30,7,4,21,15,22,7,1,7,9,1,1,7,28,22,41]⟩,⟨[r0,r1,r4,r5,r18,r21,r22,r23,r25,r29,r38,r51,r52,r55,r68,r85,r105],[6,180,118,206,6,49,54,6,122,28,49,196,129,104,196,56,28]⟩,⟨[r0,r1,r7,r11,r16,r22,r23,r26,r27,r33,r66,r92,r100],[5,108,7,16,10,40,7,3,1,5,10,130,24]⟩,⟨[r0,r1,r5,r7,r11,r16,r18,r22,r23,r27,r33,r67,r92,r100],[64,1362,12,80,212,104,95,509,104,11,67,98,1652,196]⟩,⟨[r0,r1,r7,r8,r11,r16,r19,r22,r23,r27,r33,r68,r80,r92,r100],[10,216,14,20,32,17,3,80,17,2,10,20,17,263,31]⟩,⟨[r7,r96,r99],[1,2,1]⟩,⟨[r0,r1,r7,r8,r9,r11,r16,r19,r22,r23,r33,r41,r68,r81,r92],[3,66,6,12,10,9,1,14,21,1,3,3,12,2,79]⟩,⟨[r0,r1,r11,r16,r19,r22,r27,r33,r42,r43,r69,r81,r92,r97,r100],[44,948,142,23,47,320,10,44,32,41,32,47,1209,52,187]⟩,⟨[r0,r1,r2,r7,r11,r16,r19,r22,r27,r33,r42,r43,r70,r81,r92,r100],[20,432,10,18,64,6,34,140,4,20,20,29,5,34,584,130]⟩,⟨[r0,r1,r9,r11,r16,r22,r27,r32,r33,r42,r69,r92,r97],[22,432,32,80,38,145,2,6,22,19,19,504,38]⟩,⟨[r0,r1,r2,r7,r9,r11,r16,r22,r27,r33,r44,r70,r92,r97],[30,642,10,18,63,99,15,240,9,30,20,5,752,10]⟩,⟨[r0,r1,r7,r8,r9,r11,r22,r24,r27,r30,r92,r97,r101,r122],[15,432,3,15,68,69,115,15,9,20,497,70,60,15]⟩,⟨[r0,r1,r4,r7,r11,r17,r18,r24,r28,r33,r76,r92,r101,r114],[6,116,20,2,24,100,90,3,7,8,46,156,100,14]⟩,⟨[r0,r1,r7,r9,r11,r18,r24,r29,r33,r76,r92,r97,r101,r115],[2,52,4,15,3,35,26,1,1,17,22,10,40,2]⟩]
private theorem H0:FQ.allOkB 131072 18 C0=true:=by decide +kernel
private noncomputable abbrev C1:List FQ.C:=[⟨[r0,r1,r4,r7,r8,r9,r11,r19,r22,r28,r33,r77,r92,r101,r102,r123],[7,146,4,9,19,19,24,20,45,2,8,10,171,4,4,1]⟩,⟨[r0,r1,r5,r7,r9,r11,r22,r29,r30,r33,r92,r101,r103],[2,44,7,2,8,9,15,1,1,2,42,8,2]⟩,⟨[r2,r3,r11,r14,r16,r86],[2,2,2,1,1,1]⟩,⟨[r2,r48,r93],[1,1,1]⟩,⟨[r0,r2,r3,r4,r11,r16,r22,r23,r28,r30,r33,r50,r84,r87,r94],[2,9,9,5,5,1,15,1,2,1,2,2,4,2,44]⟩,⟨[r0,r1,r2,r3,r4,r16,r18,r22,r23,r24,r28,r50,r84,r99,r104],[2,60,28,28,36,2,2,18,2,49,7,14,14,8,56]⟩,⟨[r0,r2,r3,r4,r6,r10,r18,r22,r28,r32,r84,r87,r95,r105,r116],[1,46,46,44,16,19,1,1,10,4,20,4,2,8,84]⟩,⟨[r59,r95],[1,1]⟩,⟨[r4,r13,r28,r60,r84,r87],[4,2,1,4,2,1]⟩,⟨[r2,r3,r5,r16,r20,r28,r39,r74,r95,r136,r140],[10,8,4,4,2,1,2,2,14,2,5]⟩,⟨[r0,r2,r3,r8,r10,r16,r18,r20,r22,r28,r32,r39,r50,r75,r87,r95,r136,r140],[29,532,529,124,16,6,29,3,115,33,104,3,219,62,104,552,66,229]⟩,⟨[r2,r3,r16,r18,r20,r40,r67,r95,r105,r140],[12,10,4,4,1,1,4,8,4,4]⟩,⟨[r1,r2,r3,r4,r10,r28,r50,r112,r141],[2,4,4,4,2,1,2,2,1]⟩,⟨[r0,r1,r2,r3,r4,r18,r20,r22,r28,r36,r50,r67,r117,r136,r141],[2,146,56,40,12,58,16,18,1,16,22,56,16,2,45]⟩,⟨[r0,r1,r2,r3,r16,r18,r20,r22,r29,r37,r43,r50,r67,r113,r141],[2,126,48,38,9,58,5,18,2,5,11,14,56,4,33]⟩,⟨[r0,r1,r2,r3,r5,r8,r16,r18,r22,r29,r44,r50,r67,r113,r117,r141],[2,70,8,8,20,64,32,58,18,7,32,26,56,14,24,5]⟩,⟨[r0,r1,r2,r5,r6,r16,r18,r20,r22,r29,r38,r67,r93,r113,r136,r141],[2,58,16,20,2,32,58,16,18,7,16,56,20,20,6,5]⟩,⟨[r0,r1,r5,r16,r18,r22,r23,r29,r50,r61,r67,r93,r117,r137],[1,86,52,8,29,9,8,14,11,21,28,3,8,28]⟩,⟨[r62,r88],[1,1]⟩,⟨[r2,r3,r4,r10,r28,r50,r89,r112],[2,2,4,2,1,2,1,2]⟩,⟨[r0,r1,r2,r4,r18,r20,r22,r28,r36,r50,r67,r89,r93,r113,r136],[2,48,16,12,58,16,18,1,16,14,56,45,58,4,6]⟩,⟨[r0,r1,r2,r16,r18,r20,r22,r29,r37,r43,r50,r67,r89,r93,r113],[2,60,10,9,58,5,18,2,5,11,14,56,33,28,4]⟩,⟨[r0,r1,r2,r5,r16,r18,r20,r22,r29,r38,r43,r50,r67,r89,r93,r113],[2,60,10,20,14,58,10,18,7,10,6,4,56,23,48,14]⟩,⟨[r0,r1,r5,r8,r16,r18,r22,r29,r44,r50,r67,r89,r93,r113,r136],[2,48,20,64,32,58,18,7,32,14,56,5,14,20,6]⟩,⟨[r0,r1,r5,r16,r18,r22,r23,r29,r50,r67,r89,r93,r117,r137],[2,88,20,16,58,18,16,7,22,56,21,6,16,14]⟩,⟨[r18,r63,r67,r105],[1,1,1,1]⟩,⟨[r0,r1,r2,r3,r4,r8,r18,r19,r22,r28,r50,r68,r84,r105,r106,r117],[2,60,81,81,44,45,2,53,18,9,22,45,18,53,8,16]⟩,⟨[r0,r1,r2,r3,r4,r8,r10,r16,r18,r19,r22,r23,r50,r68,r107,r142],[16,480,552,552,64,552,32,88,16,264,144,88,144,552,13,275]⟩,⟨[r4,r5,r19,r61,r74,r88,r143],[8,12,4,2,1,5,4]⟩,⟨[r56,r95],[1,1]⟩,⟨[r0,r1,r4,r8,r18,r21,r22,r23,r39,r50,r57,r68,r89,r93,r117],[1,30,4,28,1,7,9,1,7,11,15,28,22,16,8]⟩,⟨[r0,r1,r4,r5,r8,r18,r21,r22,r28,r39,r50,r58,r68,r89,r102,r117],[1,30,18,10,28,1,7,9,1,7,11,14,28,9,2,8]⟩]
private theorem H1:FQ.allOkB 65536 18 C1=true:=by decide +kernel
private noncomputable abbrev C2:List FQ.C:=[⟨[r28,r63,r74,r84],[1,4,1,2]⟩,⟨[r0,r1,r4,r5,r8,r16,r18,r21,r22,r23,r29,r39,r50,r68,r103,r117],[2,60,36,56,56,37,2,14,18,9,7,14,22,56,14,16]⟩,⟨[r2,r3,r20,r28,r40,r57,r74,r84],[4,2,1,1,1,4,1,2]⟩,⟨[r0,r1,r2,r3,r4,r8,r18,r21,r22,r28,r40,r45,r50,r58,r68,r69,r84,r117],[6,180,228,186,84,116,6,42,54,15,42,7,52,147,168,12,30,44]⟩,⟨[r0,r1,r2,r3,r4,r8,r18,r21,r22,r28,r40,r45,r50,r58,r68,r70,r84,r117],[2,60,84,66,36,36,2,14,18,7,14,1,16,51,56,2,14,12]⟩,⟨[r0,r1,r2,r3,r4,r15,r18,r21,r22,r40,r47,r50,r58,r68,r69,r117],[1,30,28,21,4,1,1,7,9,7,5,4,22,28,7,8]⟩,⟨[r0,r1,r2,r3,r4,r8,r18,r21,r22,r28,r40,r47,r50,r58,r68,r70,r84,r117],[2,60,84,64,36,28,2,14,18,7,14,2,14,51,56,3,14,12]⟩,⟨[r34,r105],[1,1]⟩,⟨[r0,r1,r5,r8,r16,r18,r23,r28,r35,r41,r50,r75,r84,r93,r117],[2,60,160,98,2,2,2,7,10,77,43,49,14,76,58]⟩,⟨[r0,r1,r5,r8,r18,r23,r28,r35,r42,r50,r57,r75,r84,r93,r117],[2,60,168,260,2,2,7,10,79,124,160,51,14,84,220]⟩,⟨[r0,r1,r2,r3,r5,r8,r18,r22,r23,r42,r50,r58,r68,r75,r80,r117],[6,180,164,164,4,196,6,12,27,49,80,125,84,7,84,76]⟩,⟨[r71,r95],[1,1]⟩,⟨[r0,r1,r2,r3,r4,r8,r15,r18,r19,r35,r42,r50,r58,r72,r81,r117],[1,30,37,37,4,24,1,1,4,5,14,9,18,9,4,4]⟩,⟨[r0,r1,r5,r8,r18,r21,r22,r32,r36,r42,r50,r68,r73,r75,r81,r93,r117],[11,170,204,376,11,59,101,20,59,20,205,212,40,62,24,96,256]⟩,⟨[r0,r1,r2,r3,r4,r8,r18,r21,r28,r32,r35,r37,r42,r45,r50,r58,r73,r81,r84],[8,208,312,305,160,140,8,7,32,4,30,7,94,12,56,172,8,28,64]⟩,⟨[r0,r1,r2,r3,r4,r6,r12,r18,r19,r22,r31,r42,r47,r49,r69,r73,r81],[2,52,31,31,3,7,6,1,16,1,1,17,23,48,18,11,16]⟩,⟨[r0,r1,r2,r4,r8,r12,r18,r19,r28,r35,r42,r47,r50,r70,r73,r81,r84,r93],[8,240,30,180,40,177,8,36,37,40,112,32,26,15,177,36,74,12]⟩,⟨[r0,r1,r2,r3,r4,r8,r18,r21,r22,r32,r38,r50,r68,r73,r75,r81,r87,r117],[20,208,86,86,52,147,20,41,89,49,41,177,133,82,7,31,8,156]⟩,⟨[r59,r93,r134],[1,1,1]⟩,⟨[r0,r1,r2,r3,r4,r7,r14,r16,r18,r22,r23,r61,r97,r104],[1,30,7,7,4,3,21,22,1,9,1,7,8,28]⟩,⟨[r56,r93,r134],[1,1,1]⟩,⟨[r2,r5,r20,r39,r57,r61,r74,r88,r93],[1,4,1,1,2,1,1,1,2]⟩,⟨[r0,r1,r2,r4,r7,r18,r20,r22,r39,r57,r67,r89,r93,r97,r105],[1,30,9,4,3,33,9,9,9,18,32,22,21,8,4]⟩,⟨[r0,r1,r2,r4,r7,r18,r20,r21,r22,r39,r51,r57,r68,r89,r93,r97,r105],[1,30,1,4,3,1,1,8,9,9,32,18,32,22,13,8,4]⟩,⟨[r2,r3,r14,r58,r88],[2,2,1,1,1]⟩,⟨[r0,r1,r2,r4,r7,r18,r20,r22,r23,r36,r58,r67,r89,r90,r93],[1,30,5,4,7,25,5,7,2,5,2,24,20,2,21]⟩,⟨[r0,r1,r2,r3,r4,r7,r18,r20,r22,r23,r37,r58,r67,r89,r90],[2,60,18,8,8,14,50,5,14,9,5,29,48,15,4]⟩,⟨[r0,r1,r2,r4,r7,r18,r20,r22,r38,r58,r67,r74,r89,r90,r93],[2,60,10,4,4,30,10,4,10,20,28,1,23,14,28]⟩,⟨[r0,r1,r2,r4,r7,r18,r20,r21,r22,r36,r51,r61,r68,r89,r93,r97],[1,30,1,4,3,1,1,7,9,8,28,1,28,22,16,8]⟩,⟨[r0,r1,r2,r3,r4,r7,r18,r21,r22,r23,r28,r37,r51,r58,r61,r68,r84,r90],[1,30,37,31,16,7,1,6,7,1,3,6,24,25,1,24,6,2]⟩,⟨[r0,r1,r2,r4,r7,r18,r20,r21,r22,r38,r41,r51,r58,r68,r89,r90,r93],[2,60,2,8,5,2,2,7,4,9,2,28,18,28,26,12,22]⟩,⟨[r2,r3,r41,r52,r91,r97],[2,2,1,1,1,2]⟩]
private theorem H2:FQ.allOkB 32768 18 C2=true:=by decide +kernel
private noncomputable abbrev C3:List FQ.C:=[⟨[r0,r1,r2,r3,r4,r7,r11,r18,r23,r33,r42,r51,r58,r61,r67,r97],[19,562,571,571,72,55,3,188,61,1,170,340,401,44,170,146]⟩,⟨[r0,r1,r2,r3,r4,r7,r14,r18,r21,r23,r36,r42,r51,r58,r61,r68,r97],[2,60,65,65,8,6,6,2,5,2,5,18,56,44,9,20,16]⟩,⟨[r71,r93,r134],[1,1,1]⟩,⟨[r0,r1,r2,r3,r4,r7,r18,r21,r23,r37,r42,r51,r58,r68,r72,r97],[2,60,70,65,8,6,2,5,2,5,18,56,44,20,14,16]⟩,⟨[r0,r1,r4,r7,r12,r15,r18,r21,r22,r23,r28,r37,r42,r51,r68,r73,r84,r93,r124],[1,30,12,7,24,2,1,3,1,1,2,3,8,20,12,24,4,12,3]⟩,⟨[r0,r1,r2,r3,r4,r7,r8,r15,r18,r22,r23,r28,r58,r68,r80,r84,r125],[1,30,64,39,40,7,20,2,1,9,8,9,31,28,28,18,25]⟩,⟨[r0,r1,r2,r3,r4,r7,r18,r21,r23,r28,r37,r42,r45,r51,r58,r68,r84,r125],[2,60,104,89,56,14,2,5,2,12,5,18,4,40,56,20,24,10]⟩,⟨[r0,r1,r2,r3,r4,r7,r18,r21,r22,r28,r32,r37,r47,r58,r68,r69,r73,r81,r84],[19,250,216,166,160,88,19,50,91,21,40,50,41,79,172,45,80,28,42]⟩,⟨[r0,r1,r2,r3,r4,r7,r18,r21,r22,r28,r37,r47,r51,r58,r68,r70,r81,r84],[8,240,372,277,180,26,8,65,72,37,65,32,40,213,224,15,36,74]⟩,⟨[r0,r1,r2,r3,r4,r10,r18,r20,r21,r22,r38,r42,r51,r52,r58,r68,r97],[1,30,28,27,4,1,1,1,4,3,5,6,28,9,22,16,24]⟩,⟨[r0,r1,r2,r4,r7,r9,r18,r20,r22,r36,r66,r89,r93,r97],[1,30,1,4,3,8,1,1,9,1,28,22,37,8]⟩,⟨[r0,r1,r2,r4,r7,r9,r18,r20,r22,r36,r67,r89,r93,r97],[1,30,8,4,3,1,29,8,9,8,28,22,23,8]⟩,⟨[r0,r1,r2,r4,r7,r9,r18,r20,r21,r22,r36,r51,r68,r89,r93,r97],[1,30,1,4,3,1,1,1,7,9,8,28,28,22,16,8]⟩,⟨[r2,r3,r20,r28,r37,r57,r74,r84],[4,2,1,1,1,4,1,2]⟩,⟨[r0,r1,r2,r5,r11,r18,r20,r28,r33,r38,r41,r52,r57,r74,r84,r93,r97],[4,104,67,208,6,2,67,10,2,67,34,159,134,64,20,133,220]⟩,⟨[r0,r1,r2,r3,r4,r7,r11,r18,r23,r28,r33,r42,r51,r57,r84,r89,r97],[4,104,14,14,48,8,6,2,3,10,2,34,68,71,20,64,20]⟩,⟨[r0,r1,r4,r7,r9,r18,r22,r23,r58,r66,r89,r93,r97],[1,30,4,3,7,1,9,1,1,28,21,35,8]⟩,⟨[r0,r1,r2,r4,r7,r18,r20,r22,r28,r36,r67,r84,r89,r93,r97],[2,60,16,12,6,58,16,18,1,16,56,2,45,46,16]⟩,⟨[r0,r1,r2,r3,r4,r7,r18,r20,r22,r23,r37,r41,r58,r67,r89],[2,60,10,4,8,14,42,3,10,9,3,8,21,40,23]⟩,⟨[r0,r1,r2,r4,r18,r20,r22,r28,r38,r41,r58,r67,r84,r89,r93,r97],[10,300,38,68,122,38,6,7,38,84,76,112,14,151,32,64]⟩,⟨[r0,r1,r2,r3,r4,r7,r18,r23,r28,r42,r51,r58,r67,r84,r89,r97],[2,60,58,58,16,6,22,7,2,18,36,43,20,4,3,16]⟩,⟨[r0,r1,r4,r7,r18,r21,r22,r23,r36,r51,r58,r68,r89,r93,r97],[1,30,4,3,1,7,9,1,7,28,1,28,21,14,8]⟩,⟨[r0,r1,r2,r3,r4,r7,r18,r21,r22,r23,r37,r51,r58,r68,r72,r97],[1,30,35,28,4,3,1,7,9,1,7,28,22,28,7,8]⟩,⟨[r0,r1,r2,r4,r7,r12,r15,r18,r21,r22,r23,r28,r37,r51,r68,r73,r84,r93,r124],[1,30,4,12,7,24,2,1,7,9,1,2,7,20,28,24,4,16,3]⟩,⟨[r0,r1,r2,r3,r4,r7,r15,r18,r22,r23,r28,r51,r58,r68,r80,r84,r125],[1,30,64,39,40,7,2,1,9,8,9,20,31,28,28,18,25]⟩,⟨[r0,r1,r2,r3,r4,r7,r18,r21,r22,r28,r37,r45,r51,r58,r68,r81,r84,r125],[1,30,48,39,24,7,1,8,9,5,8,2,20,27,28,4,10,1]⟩,⟨[r0,r1,r2,r3,r4,r7,r18,r21,r22,r28,r37,r47,r58,r68,r70,r81,r84,r125],[2,60,108,73,60,4,2,15,18,13,15,8,57,56,5,4,26,10]⟩,⟨[r0,r1,r2,r3,r4,r10,r18,r20,r21,r22,r38,r51,r58,r68,r89,r97],[1,30,16,15,4,7,1,1,7,9,8,28,16,28,6,12]⟩,⟨[r0,r1,r5,r9,r15,r18,r22,r23,r34,r51,r52,r75,r93,r97],[1,30,84,7,1,1,31,1,72,40,39,22,121,92]⟩,⟨[r0,r1,r5,r16,r18,r23,r28,r35,r41,r51,r52,r75,r84,r93,r97],[2,60,160,2,2,2,7,10,77,98,15,49,14,76,58]⟩,⟨[r0,r1,r5,r18,r23,r28,r35,r42,r51,r52,r57,r75,r84,r93,r97],[2,60,168,2,2,7,10,79,260,96,160,51,14,84,220]⟩,⟨[r0,r1,r5,r14,r18,r22,r26,r28,r51,r52,r58,r66,r75,r84,r97],[6,180,20,109,6,86,12,21,64,46,121,232,32,42,176]⟩]
private theorem H3:FQ.allOkB 32768 18 C3=true:=by decide +kernel
private noncomputable abbrev C4:List FQ.C:=[⟨[r0,r1,r2,r3,r4,r7,r18,r23,r28,r35,r42,r51,r58,r67,r84,r97],[4,120,140,140,44,12,32,11,7,6,42,84,95,28,14,32]⟩,⟨[r0,r1,r2,r3,r4,r7,r18,r23,r35,r42,r51,r58,r72,r97],[1,30,35,35,4,3,1,1,5,14,28,22,7,8]⟩,⟨[r0,r1,r2,r3,r4,r7,r15,r18,r23,r28,r35,r42,r51,r58,r84,r124],[1,30,36,39,12,7,2,1,1,2,5,14,20,24,4,3]⟩,⟨[r0,r1,r2,r3,r4,r7,r8,r18,r21,r22,r28,r36,r58,r68,r81,r84,r97,r125],[1,30,120,75,96,3,28,1,8,9,23,8,45,28,4,46,8,45]⟩,⟨[r0,r1,r2,r3,r4,r7,r18,r21,r22,r23,r28,r37,r45,r51,r58,r68,r84,r125],[1,30,52,40,28,7,1,7,9,1,6,7,2,20,28,28,12,5]⟩,⟨[r0,r1,r2,r3,r4,r7,r10,r15,r18,r21,r22,r28,r38,r58,r68,r81,r84,r125],[1,30,64,42,40,2,3,7,1,8,9,9,8,31,28,4,18,22]⟩,⟨[r0,r2,r3,r4,r7,r11,r14,r22,r28,r30,r33,r43,r84,r87,r135],[2,51,51,5,2,3,1,15,2,1,2,1,4,3,44]⟩,⟨[r0,r2,r3,r4,r11,r16,r22,r28,r30,r33,r44,r51,r84,r87,r97,r135],[2,55,55,5,7,2,15,2,1,2,2,4,4,1,4,44]⟩,⟨[r0,r1,r5,r7,r9,r16,r18,r22,r23,r29,r66,r85,r93,r97],[1,30,80,3,49,1,1,9,1,21,28,42,115,8]⟩,⟨[r0,r1,r5,r7,r9,r16,r18,r22,r23,r29,r67,r85,r93,r97],[1,30,52,3,21,8,29,9,8,14,28,28,59,8]⟩,⟨[r0,r1,r2,r5,r7,r8,r9,r18,r20,r21,r22,r29,r36,r68,r85,r93,r97],[1,30,1,84,3,28,45,1,1,7,9,22,8,28,44,100,8]⟩,⟨[r0,r1,r3,r5,r7,r8,r9,r18,r21,r22,r23,r29,r37,r64,r68,r85,r93,r97],[1,30,22,84,3,28,22,1,7,9,1,22,7,29,28,44,122,8]⟩,⟨[r0,r1,r5,r7,r8,r9,r16,r18,r22,r23,r29,r68,r80,r85,r93,r97],[1,30,52,3,28,21,8,1,9,8,14,28,28,28,59,8]⟩,⟨[r0,r3,r4,r5,r7,r9,r11,r19,r21,r22,r30,r33,r37,r71,r81,r130],[8,9,20,32,8,12,36,4,3,60,4,8,3,176,16,12]⟩,⟨[r0,r2,r3,r5,r6,r11,r15,r16,r22,r30,r33,r49,r69,r71,r81,r131,r150],[6,22,12,9,8,27,7,3,45,3,6,56,14,132,2,10,2]⟩,⟨[r0,r2,r3,r5,r6,r11,r16,r22,r30,r33,r49,r70,r71,r81,r131,r150],[2,26,4,3,12,9,1,15,1,2,56,7,44,3,8,3]⟩,⟨[r51,r78],[1,1]⟩,⟨[r51,r79,r148],[2,2,1]⟩,⟨[r0,r2,r3,r5,r7,r9,r11,r19,r21,r22,r23,r33,r37,r45,r68,r71,r128,r149],[204,96,89,192,168,452,756,204,7,1584,62,252,7,30,168,4104,64,24]⟩,⟨[r0,r2,r4,r11,r18,r19,r21,r22,r33,r37,r47,r52,r68,r69,r71,r93,r97],[8,7,16,12,4,108,7,68,4,7,28,36,136,40,208,11,64]⟩,⟨[r2,r3,r11,r16,r46,r52,r70,r97,r120,r146],[12,10,6,3,4,6,1,8,6,3]⟩,⟨[r0,r2,r4,r7,r9,r13,r16,r18,r21,r22,r37,r47,r68,r71,r93,r126,r147],[1,7,4,17,7,16,14,1,7,9,7,14,28,30,34,20,8]⟩,⟨[r2,r3,r4,r16,r28,r46,r52,r70,r120,r127,r132],[12,10,12,3,3,4,6,1,12,8,6]⟩,⟨[r0,r2,r4,r7,r18,r19,r21,r22,r37,r47,r68,r70,r71,r93,r97,r121],[6,41,24,6,6,132,9,54,9,20,168,16,180,11,8,42]⟩,⟨[r0,r2,r3,r4,r7,r9,r16,r18,r19,r22,r23,r68,r71,r97,r129,r149],[3,225,225,12,9,7,10,87,56,27,10,84,90,24,28,42]⟩,⟨[r0,r5,r7,r9,r11,r22,r29,r30,r33,r71,r93,r133],[2,7,2,8,9,15,1,1,2,44,2,2]⟩,⟨[r0,r2,r3,r5,r7,r9,r11,r16,r21,r22,r30,r33,r37,r71,r131,r151],[18,45,39,27,18,59,81,9,1,135,9,18,1,396,5,4]⟩,⟨[r2,r65,r72],[1,1,1]⟩,⟨[r0,r1,r3,r8,r12,r13,r18,r21,r22,r29,r32,r37,r50,r68,r73,r81,r85,r124],[1,14,2,10,1,2,1,3,5,1,2,3,7,10,7,2,2,5]⟩,⟨[r0,r1,r2,r4,r8,r12,r13,r18,r21,r22,r37,r43,r45,r50,r68,r73,r81,r93],[5,150,36,20,100,73,37,5,36,45,36,4,10,35,140,110,4,79]⟩,⟨[r0,r1,r2,r4,r8,r12,r13,r18,r21,r22,r37,r44,r45,r50,r68,r73,r81,r93],[5,150,36,20,100,73,37,5,36,45,36,8,14,35,140,110,4,79]⟩,⟨[r2,r6,r47,r49,r69,r93,r125],[1,1,1,4,1,1,1]⟩]
private theorem H4:FQ.allOkB 262144 18 C4=true:=by decide +kernel
private noncomputable abbrev C5:List FQ.C:=[⟨[r0,r1,r2,r4,r12,r13,r18,r21,r22,r37,r47,r49,r50,r68,r70,r73,r81,r93],[5,150,64,20,73,37,5,36,45,36,20,12,7,140,14,110,4,107]⟩,⟨[r0,r1,r3,r4,r7,r12,r15,r18,r21,r22,r37,r51,r68,r73,r81,r93,r97,r108],[1,30,1,4,5,22,1,1,8,9,8,24,28,22,4,16,4,9]⟩,⟨[r0,r1,r2,r4,r7,r12,r13,r18,r21,r22,r37,r43,r45,r51,r68,r73,r93,r109],[1,30,8,4,7,14,8,1,7,9,7,1,2,20,28,22,16,1]⟩,⟨[r0,r1,r2,r4,r7,r12,r13,r18,r21,r22,r37,r43,r47,r51,r68,r73,r93,r109],[1,30,8,4,7,14,8,1,7,9,7,3,4,20,28,22,16,1]⟩,⟨[r0,r1,r2,r4,r7,r12,r13,r18,r21,r22,r37,r44,r45,r51,r68,r73,r93,r109],[1,30,8,4,7,14,8,1,7,9,7,2,3,20,28,22,16,1]⟩,⟨[r0,r1,r2,r4,r12,r18,r21,r22,r28,r37,r47,r52,r68,r69,r73,r93,r97,r144],[3,90,21,16,67,3,21,27,1,21,17,16,76,21,67,71,32,2]⟩,⟨[r0,r1,r2,r12,r18,r21,r22,r23,r29,r37,r47,r68,r69,r73,r93,r145],[1,30,7,21,1,7,9,4,1,7,11,36,7,21,21,2]⟩,⟨[r0,r2,r4,r12,r18,r21,r22,r28,r37,r44,r52,r68,r70,r73,r93,r97,r118,r152],[12,178,228,405,12,84,108,45,84,20,78,336,47,309,556,136,96,90]⟩,⟨[r0,r1,r2,r5,r7,r13,r18,r21,r22,r29,r37,r47,r68,r70,r73,r93,r138,r153],[3,182,31,24,21,57,3,21,27,9,21,22,84,5,57,8,20,18]⟩,⟨[r0,r2,r4,r12,r18,r21,r22,r28,r37,r44,r52,r68,r70,r73,r93,r118,r132,r139],[4,78,188,275,4,28,36,43,28,44,82,112,25,131,148,144,86,120]⟩,⟨[r0,r1,r2,r4,r7,r12,r18,r21,r22,r37,r47,r68,r70,r73,r93,r97,r119],[3,90,37,12,3,45,3,21,27,21,10,84,8,66,64,4,21]⟩,⟨[r0,r1,r2,r4,r7,r12,r13,r18,r21,r22,r29,r37,r47,r68,r70,r73,r93,r133],[2,60,24,4,4,25,18,2,14,18,1,14,8,56,5,43,44,2]⟩,⟨[r0,r1,r5,r9,r15,r16,r18,r21,r22,r23,r29,r38,r68,r85,r93,r99],[1,30,52,21,7,8,1,7,9,1,14,7,28,28,59,4]⟩]
private theorem H5:FQ.allOkB 32768 18 C5=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 63100500 in
theorem companionFrame53_1 {k l s a d o Z i b t R H T g e m C W:ℤ}
  (n:0 ≤ i-b)
  (p:0 ≤ -i+e)
  (x:0≤1-e)
  (r:0≤H)
  (L:0≤1-i-H)
  (d2:0 ≤ -2*d+o)
  (w:0≤1+2*d-o)
  (P:0≤g)
  (Q:0≤a)
  (b1:0 ≤ -a-2*d+3*o+i)
  (a0:0≤Z)
  (a9:0≤1-Z)
  (b5:0≤a-Z)
  (c8:0 ≤ m)
  (a7:0≤2*o+4*g-m)
  (M:0≤k+2*i-m)
  (f3:0 ≤ s)
  (h:0≤t)
  (a8:0≤k+3*i+T)
  (V:0≤1+4*R-e+C)
  (A:0≤1+4*T+C)
  (j:0 ≤ -l+2*s-o)
  (F:0≤2*a+2*i+4*R+m)
  (f1:0≤k+2*i)
  (c3:0≤1+2*d+i)
  (f2:0≤a+i+2*R+m)
  (c9:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (D:0 ≤ -k+2*a-4*H+2*W)
  (U:0≤k-2*a+4*H-2*W)
  (c0:0≤9*k-l-10*s+2*a+4*d-o-3*Z+31*i+3*H)
  (f4:0≤17*k-22*s+5*a+6*d-5*Z+58*i-8*b+t+2*R+5*H)
  (c4:0≤7*k-2*l-5*s+2*a-2*Z+24*i-8*b+R)
  (a2:0≤17*k-l-20*s+5*a+10*d-3*o-3*Z+56*i-8*b+t+2*R+4*H)
  (b0:0 ≤ -s∨0≤l-2*s+o)
  (f:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (a3:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (K:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (O:0≤2*a+2*i+4*R-m∨0≤a-o+i+2*R-2*g+m)
  (E:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (q:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (b2:0 ≤ -b∨0 ≤ -1+a∨0 ≤ -1+k+2*i-m)
  (u:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (N:0 ≤ -b∨0 ≤ -a∨0 ≤ -2+a∨0≤1+k∨0≤R)
  (d8:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (c:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (B:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (y:0 ≤ -b∨0≤a-m∨0≤k+Z-m)
  (a1:0≤k-2*a-4*R+4*H∨0≤k+l-o+4*H-2*g)
  (d3:0 ≤ -l-o-2*t-2*R∨0 ≤ -l-o-2*T-2*g)
  (c5:0 ≤ -g∨0 ≤ -t)
  (I:0 ≤ -R+T∨0 ≤ -8+R-T)
  (d9:0≤t-g∨0 ≤ -4-t+g)
  (z:0 ≤ -2-W∨0≤W)
  (b7:0 ≤ -4-k-2*Z∨0≤k+2*Z)
  (J:0 ≤ -2-k∨0≤k)
  (c7:0 ≤ -l+o∨0 ≤ -2+l-o)
  (v:0 ≤ -i∨0 ≤ -1+i)
  (b3:0 ≤ -b∨0 ≤ -1+b)
  (G:0 ≤ -1-d∨0≤d)
  (a6:0 ≤ -1-o∨0≤o)
  (b8:0 ≤ -1-R∨0≤R)
  (c1:0≤2*R-W∨0 ≤ -4-2*R+W)
  (S:0 ≤ -s∨0 ≤ -1+s)
  (e0:0 ≤ -8*s+R-T∨0 ≤ -8+8*s-R+T)
  (d0:0≤4+a-i+e-m∨0 ≤ -6-a+i-e+m)
  (e1:0 ≤ -8-6*t-2*R+2*T+6*g∨0≤6*t+2*R-2*T-6*g)
  (b4:0 ≤ -2-2*o-W∨0≤2*o+W)
  (e2:0 ≤ -W∨0 ≤ -2+W)
  (a5:0≤d-o∨0 ≤ -1-d+o)
  (d4:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (d5:0 ≤ -a∨0 ≤ -1+a)
  (e3:0 ≤ -4*o+t-g∨0 ≤ -4+4*o-t+g)
  (a4:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (e4:0 ≤ -d∨0 ≤ -1+d)
  (e5:0 ≤ -8-8*i+R-T∨0≤8*i-R+T)
  (d1:0≤6+a-i+e-m∨0 ≤ -8-a+i-e+m)
  (c6:0 ≤ -2*R-W∨0 ≤ -4+2*R+W)
  (b9:0 ≤ -i+b∨0 ≤ -1+i-b)
  (b6:0 ≤ -2-2*b-W∨0≤2*b+W)
  (e6:0 ≤ -d+b∨0 ≤ -1+d-b)
  (c2:0 ≤ -k-2*b∨0 ≤ -2+k+2*b)
  (e7:0 ≤ -8-R+T∨0≤R-T)
  (e8:0 ≤ -4*s+2*R-4*T-W∨0 ≤ -4+4*s-2*R+4*T+W)
  (e9:0 ≤ -4-k-2*Z-4*R∨0≤k+2*Z+4*R)
  (d6:0≤2*t-2*g∨0 ≤ -8-2*t+2*g)
  (d7:0 ≤ -9*R+T∨0 ≤ -8+9*R-T)
  (f0:0 ≤ -4*b-2*R-W∨0 ≤ -4+4*b+2*R+W) :
    0≤22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H:=by
 by_contra hneg
 have hc:22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H ≤ -1:=Int.le_sub_one_of_lt (Int.not_le.mp hneg)
 let env:List ℤ:=[k,l,s,a,d,o,Z,i,b,t,R,H,T,g,e,m,C,W]
 have hc:FQ.rden env r0:=hc
 have n:FQ.rden env r1:=n
 have p:FQ.rden env r2:=p
 have x:FQ.rden env r3:=x
 have r:FQ.rden env r4:=r
 have L:FQ.rden env r5:=L
 have d2:FQ.rden env r6:=d2
 have w:FQ.rden env r7:=w
 have P:FQ.rden env r8:=P
 have Q:FQ.rden env r9:=Q
 have b1:FQ.rden env r10:=b1
 have a0:FQ.rden env r11:=a0
 have a9:FQ.rden env r12:=a9
 have b5:FQ.rden env r13:=b5
 have c8:FQ.rden env r14:=c8
 have a7:FQ.rden env r15:=a7
 have M:FQ.rden env r16:=M
 have f3:FQ.rden env r17:=f3
 have h:FQ.rden env r18:=h
 have a8:FQ.rden env r19:=a8
 have V:FQ.rden env r20:=V
 have A:FQ.rden env r21:=A
 have j:FQ.rden env r22:=j
 have F:FQ.rden env r23:=F
 have f1:FQ.rden env r24:=f1
 have c3:FQ.rden env r25:=c3
 have f2:FQ.rden env r26:=f2
 have c9:FQ.rden env r27:=c9
 have D:FQ.rden env r28:=D
 have U:FQ.rden env r29:=U
 have c0:FQ.rden env r30:=c0
 have f4:FQ.rden env r31:=f4
 have c4:FQ.rden env r32:=c4
 have a2:FQ.rden env r33:=a2
 have b0:FQ.rden env r34 ∨ FQ.rden env r35:=b0
 have f:FQ.rden env r36 ∨ FQ.rden env r37 ∨ FQ.rden env r38:=f
 have a3:FQ.rden env r39 ∨ FQ.rden env r40:=a3
 have K:FQ.rden env r41 ∨ FQ.rden env r42:=K
 have O:FQ.rden env r43 ∨ FQ.rden env r44:=O
 have E:FQ.rden env r45 ∨ FQ.rden env r46 ∧ FQ.rden env r47:=E
 have q:FQ.rden env r48 ∨ FQ.rden env r49 ∧ FQ.rden env r50 ∨ FQ.rden env r51 ∧ FQ.rden env r52:=q
 have b2:FQ.rden env r53 ∨ FQ.rden env r54 ∨ FQ.rden env r55:=b2
 have u:FQ.rden env r56 ∨ FQ.rden env r57 ∨ FQ.rden env r58:=u
 have N:FQ.rden env r59 ∨ FQ.rden env r60 ∨ FQ.rden env r61 ∨ FQ.rden env r62 ∨ FQ.rden env r63:=N
 have d8:FQ.rden env r64 ∨ FQ.rden env r65:=d8
 have c:FQ.rden env r66 ∨ FQ.rden env r67 ∨ FQ.rden env r68:=c
 have B:FQ.rden env r69 ∨ FQ.rden env r70:=B
 have y:FQ.rden env r71 ∨ FQ.rden env r72 ∨ FQ.rden env r73:=y
 have a1:FQ.rden env r74 ∨ FQ.rden env r75:=a1
 have d3:FQ.rden env r76 ∨ FQ.rden env r77:=d3
 have c5:FQ.rden env r78 ∨ FQ.rden env r79:=c5
 have I:FQ.rden env r80 ∨ FQ.rden env r81:=I
 have d9:FQ.rden env r82 ∨ FQ.rden env r83:=d9
 have z:FQ.rden env r84 ∨ FQ.rden env r85:=z
 have b7:FQ.rden env r86 ∨ FQ.rden env r87:=b7
 have J:FQ.rden env r88 ∨ FQ.rden env r89:=J
 have c7:FQ.rden env r90 ∨ FQ.rden env r91:=c7
 have v:FQ.rden env r92 ∨ FQ.rden env r93:=v
 have b3:FQ.rden env r94 ∨ FQ.rden env r95:=b3
 have G:FQ.rden env r96 ∨ FQ.rden env r97:=G
 have a6:FQ.rden env r98 ∨ FQ.rden env r99:=a6
 have b8:FQ.rden env r100 ∨ FQ.rden env r101:=b8
 have c1:FQ.rden env r102 ∨ FQ.rden env r103:=c1
 have S:FQ.rden env r104 ∨ FQ.rden env r105:=S
 have e0:FQ.rden env r106 ∨ FQ.rden env r107:=e0
 have d0:FQ.rden env r108 ∨ FQ.rden env r109:=d0
 have e1:FQ.rden env r110 ∨ FQ.rden env r111:=e1
 have b4:FQ.rden env r112 ∨ FQ.rden env r113:=b4
 have e2:FQ.rden env r114 ∨ FQ.rden env r115:=e2
 have a5:FQ.rden env r116 ∨ FQ.rden env r117:=a5
 have d4:FQ.rden env r118 ∨ FQ.rden env r119:=d4
 have d5:FQ.rden env r120 ∨ FQ.rden env r121:=d5
 have e3:FQ.rden env r122 ∨ FQ.rden env r123:=e3
 have a4:FQ.rden env r124 ∨ FQ.rden env r125:=a4
 have e4:FQ.rden env r126 ∨ FQ.rden env r127:=e4
 have e5:FQ.rden env r128 ∨ FQ.rden env r129:=e5
 have d1:FQ.rden env r130 ∨ FQ.rden env r131:=d1
 have c6:FQ.rden env r132 ∨ FQ.rden env r133:=c6
 have b9:FQ.rden env r134 ∨ FQ.rden env r135:=b9
 have b6:FQ.rden env r136 ∨ FQ.rden env r137:=b6
 have e6:FQ.rden env r138 ∨ FQ.rden env r139:=e6
 have c2:FQ.rden env r140 ∨ FQ.rden env r141:=c2
 have e7:FQ.rden env r142 ∨ FQ.rden env r143:=e7
 have e8:FQ.rden env r144 ∨ FQ.rden env r145:=e8
 have e9:FQ.rden env r146 ∨ FQ.rden env r147:=e9
 have d6:FQ.rden env r148 ∨ FQ.rden env r149:=d6
 have d7:FQ.rden env r150 ∨ FQ.rden env r151:=d7
 have f0:FQ.rden env r152 ∨ FQ.rden env r153:=f0
 let _k0:=FQ.applyCB env 131072 18 C0 H0
 let _k1:=FQ.applyCB env 65536 18 C1 H1
 let _k2:=FQ.applyCB env 32768 18 C2 H2
 let _k3:=FQ.applyCB env 32768 18 C3 H3
 let _k4:=FQ.applyCB env 262144 18 C4 H4
 let _k5:=FQ.applyCB env 32768 18 C5 H5
 rcases a6 with a6|a6
 ·rcases q with q|q|q
  ·exact _k0 0 rfl p Q b1 c3 q a6
  ·exact _k0 1 rfl c8 a7 q.1 a6
  ·rcases z with z|z
   ·exact _k0 2 rfl p x r w b1 c8 M D z a6
   ·rcases S with S|S
    ·exact _k0 3 rfl hc n L Q b1 M h j F c3 U z a6 S
    ·{rcases b2 with b2|b2|b2;{rcases c with c|c|c;{exact _k0 4 rfl c S};{exact _k0 5 rfl hc L b1 M h j F c3 U b2 c z a6 S};{rcases I with I|I;{exact _k0 6 rfl hc L w b1 M h j F U q.1 b2 c I z a6 S};{rcases f with f|f|f;{exact _k0 7 rfl hc L Q h A j c3 U f q.1 b2 c I z a6 S};{rcases d9 with d9|d9;{exact _k0 8 rfl hc p x r Q a7 a8 A j F c3 f b2 c I d9 a6};{rcases e1 with e1|e1;{exact _k0 9 rfl hc p x r w Q a7 M h a8 j F b2 c e1};{rcases c5 with c5|c5;{exact _k0 10 rfl h c5 d9};{exact _k0 11 rfl hc p r w Q a7 M a8 A j f b2 c c5 a6 e1}}}};{exact _k0 12 rfl hc L Q a0 a7 M a8 A j c3 U c0 a2 f b2 c I z}}}};{exact _k0 13 rfl r L w b1 b2 a6};{rcases c with c|c|c;{exact _k0 4 rfl c S};{exact _k0 14 rfl hc n L w b1 h j F U b2 c z a6 S};{rcases f with f|f|f;{exact _k0 15 rfl hc n L w Q a7 h A j f2 U f q.1 c z S};{rcases y with y|y|y;{exact _k0 16 rfl hc p r L Q a7 h A j F c3 f b2 c y a6};{exact _k0 17 rfl hc n p L h A j F c3 U f q.1 q.2 c y z a6 S};{exact _k0 18 rfl hc n p r w b1 b5 a7 h A j F c3 f c y a6}};{exact _k0 19 rfl hc n r L h A j F c3 U f q.1 q.2 b2 c z S}}}}
 ·rcases v with v|v
  ·rcases b8 with b8|b8
   ·rcases c with c|c|c
    ·exact _k0 20 rfl hc n w a0 M j F f2 c9 a2 c v b8
    ·exact _k0 21 rfl hc n L w a0 M h j F c9 a2 c v b8
    ·{rcases I with I|I;{exact _k0 22 rfl hc n w P a0 M a8 j F c9 a2 c I v b8};{rcases G with G|G;{exact _k0 23 rfl w G a6};{rcases K with K|K;{exact _k0 24 rfl hc n w P Q a0 M a8 j F a2 K c I v};{rcases O with O|O;{rcases B with B|B;{exact _k0 25 rfl hc n a0 M a8 j c9 a2 K O B I v G b8};{exact _k0 26 rfl hc n p w a0 M a8 j c9 a2 K O B I v b8}};{rcases B with B|B;{exact _k0 27 rfl hc n Q a0 M j c9 c4 a2 K B v G};{exact _k0 28 rfl hc n p w Q a0 M j c9 a2 O B v G}}}}}}
   ·rcases G with G|G
    ·exact _k0 23 rfl w G a6
    ·{rcases e3 with e3|e3;{exact _k0 29 rfl hc n w P Q a0 j f1 c9 c0 v G b8 e3};{rcases d3 with d3|d3;{rcases e2 with e2|e2;{exact _k0 30 rfl hc n r w a0 f3 h f1 D a2 d3 v b8 e2};{exact _k0 31 rfl hc n w Q a0 h f1 U a2 d3 v G b8 e2}};{rcases c1 with c1|c1;{exact _k1 0 rfl hc n r w P Q a0 a8 j D a2 d3 v b8 c1 e3};{exact _k1 1 rfl hc n L w Q a0 j U c0 a2 v b8 c1}}}}
  ·rcases G with G|G
   ·exact _k0 23 rfl w G a6
   ·rcases z with z|z
    ·{rcases b7 with b7|b7;{exact _k1 2 rfl p x a0 c8 M b7};{rcases q with q|q|q;{exact _k1 3 rfl p q v};{rcases b3 with b3|b3;{exact _k1 4 rfl hc p x r a0 M j F D c0 a2 q.2 z b7 b3};{rcases S with S|S;{exact _k1 5 rfl hc n p x r M h j F f1 D q.2 z a6 S};{rcases a5 with a5|a5;{exact _k1 6 rfl hc p x r d2 b1 h j D c4 z b7 b3 S a5};{rcases c with c|c|c;{exact _k0 4 rfl c S};{rcases N with N|N|N|N|N;{exact _k1 7 rfl N b3};{exact _k1 8 rfl r b5 D N z b7};{rcases b6 with b6|b6;{rcases c2 with c2|c2;{rcases a3 with a3|a3;{rcases a1 with a1|a1;{exact _k1 9 rfl p x L M V D a3 a1 b3 b6 c2};{exact _k1 10 rfl hc p x P b1 M h V j D c4 a3 q.2 a1 b7 b3 b6 c2}};{exact _k1 11 rfl p x M h V a3 c b3 S c2}};{rcases b4 with b4|b4;{exact _k1 12 rfl n p x r b1 D q.2 b4 c2};{rcases f with f|f|f;{exact _k1 13 rfl hc n p x r h V j D f q.2 c a5 b6 c2};{rcases O with O|O;{exact _k1 14 rfl hc n p x M h V j U f O q.2 c b4 c2};{exact _k1 15 rfl hc n p x L P M h j U O q.2 c b4 a5 c2}};{exact _k1 16 rfl hc n p L d2 M h V j U f c v b4 b6 c2}}}};{exact _k1 17 rfl hc n L M h j F U q.2 N c v a5 b6}};{rcases J with J|J;{exact _k1 18 rfl N J};{rcases b6 with b6|b6;{rcases b4 with b4|b4;{exact _k1 19 rfl p x r b1 D q.2 J b4};{rcases O with O|O;{rcases f with f|f|f;{exact _k1 20 rfl hc n p r h V j D f q.2 c J v b4 b6};{exact _k1 21 rfl hc n p M h V j U f O q.2 c J v b4};{exact _k1 22 rfl hc n p L M h V j U f O q.2 c J v b4}};{exact _k1 23 rfl hc n L P M h j U O q.2 c J v b4 b6}}};{exact _k1 24 rfl hc n L M h j F U q.2 c J v a5 b6}}};{exact _k1 25 rfl h N c S}};{rcases e0 with e0|e0;{exact _k1 26 rfl hc n p x r P h a8 j D q.2 c z S e0 a5};{rcases a1 with a1|a1;{rcases e7 with e7|e7;{exact _k1 27 rfl hc n p x r P b1 M h a8 j F q.2 c e0 e7};{rcases a3 with a3|a3;{rcases c1 with c1|c1;{rcases N with N|N|N|N|N;{exact _k1 7 rfl N b3};{exact _k1 8 rfl r b5 D N z b7};{rcases J with J|J;{exact _k1 28 rfl r L a8 N a1 J e7};{rcases u with u|u|u;{exact _k1 29 rfl u b3};{exact _k1 30 rfl hc n r P h A j F a3 q.2 u c J v a5};{exact _k1 31 rfl hc n r L P h A j D a3 q.2 u c J c1 a5}}};{rcases J with J|J;{exact _k1 18 rfl N J};{rcases u with u|u|u;{exact _k1 29 rfl u b3};{exact _k1 30 rfl hc n r P h A j F a3 q.2 u c J v a5};{exact _k1 31 rfl hc n r L P h A j D a3 q.2 u c J c1 a5}}};{exact _k2 0 rfl D N a1 z}};{exact _k2 1 rfl hc n r L P M h A j F U a3 q.2 c c1 a5}};{rcases u with u|u|u;{exact _k1 29 rfl u b3};{exact _k2 2 rfl p x V D a3 u a1 z};{rcases E with E|E;{rcases B with B|B;{exact _k2 3 rfl hc n p x r P h A j D a3 E q.2 u c B z a5};{exact _k2 4 rfl hc n p x r P h A j D a3 E q.2 u c B z a5}};{rcases B with B|B;{exact _k2 5 rfl hc n p x r a7 h A j a3 E.2 q.2 u c B a5};{exact _k2 6 rfl hc n p x r P h A j D a3 E.2 q.2 u c B z a5}}}}}};{rcases b0 with b0|b0;{exact _k2 7 rfl b0 S};{rcases K with K|K;{exact _k2 8 rfl hc n L P M h F D b0 K q.2 a1 z v a5};{rcases u with u|u|u;{exact _k1 29 rfl u b3};{exact _k2 9 rfl hc n L P h F D b0 K q.2 u a1 z v a5};{rcases I with I|I;{exact _k2 10 rfl hc n p x L P h j F K q.2 u c a1 I a5};{rcases y with y|y|y;{exact _k2 11 rfl y b3};{exact _k2 12 rfl hc n p x r P a7 h a8 b0 K q.2 u y I a5};{rcases f with f|f|f;{exact _k2 13 rfl hc n L P h A j c4 f K q.2 c y a1 I v a5};{rcases E with E|E;{exact _k2 14 rfl hc n p x r P h A D c4 b0 f K E q.2 u y I z};{rcases B with B|B;{exact _k2 15 rfl hc n p x r d2 a9 h a8 j f4 K E.2 q.1 B y I};{exact _k2 16 rfl hc n p r P a9 h a8 D b0 K E.2 q.2 B y I z v}}};{exact _k2 17 rfl hc n p x r P h A j c4 f q.2 c y a1 I b7 a5}}}}}}}}}}}}};{rcases b9 with b9|b9;{rcases a1 with a1|a1;{rcases N with N|N|N|N|N;{exact _k2 18 rfl N v b9};{exact _k1 8 rfl r b5 D N z b7};{rcases S with S|S;{exact _k2 19 rfl hc n p x r w c8 M h j F N G S};{rcases u with u|u|u;{exact _k2 20 rfl u v b9};{rcases a3 with a3|a3;{rcases J with J|J;{exact _k2 21 rfl p L V a3 u N a1 J v};{rcases c with c|c|c;{exact _k0 4 rfl c S};{exact _k2 22 rfl hc n p r w h V j a3 u c J v G S};{exact _k2 23 rfl hc n p r w h V A j a3 q.1 u c J v G S}}};{exact _k2 2 rfl p x V D a3 u a1 z}};{rcases K with K|K;{rcases J with J|J;{exact _k2 24 rfl p x c8 u J};{rcases c7 with c7|c7;{rcases c with c|c|c;{exact _k0 4 rfl c S};{rcases f with f|f|f;{exact _k2 25 rfl hc n p r w h V j F f u c J c7 v};{exact _k2 26 rfl hc n p x r w h V j F f u c J c7};{exact _k2 27 rfl hc n p r w h V j f u c a1 J c7 v}};{rcases f with f|f|f;{exact _k2 28 rfl hc n p r w h V A j f q.1 N c J v G};{exact _k2 29 rfl hc n p x r w h A j F D f q.1 u N c z c7};{exact _k2 30 rfl hc n p r w h V A j f K q.1 u c J c7 v}}};{exact _k2 31 rfl p x K q.2 c7 G}}};{rcases c with c|c|c;{exact _k0 4 rfl c S};{exact _k3 0 rfl hc n p x r w a0 h F a2 K q.1 u N c G};{rcases f with f|f|f;{exact _k3 1 rfl hc n p x r w c8 h A F f K q.1 u N c G};{rcases y with y|y|y;{exact _k3 2 rfl y v b9};{exact _k3 3 rfl hc n p x r w h A F f K q.1 u c y G};{rcases a4 with a4|a4;{exact _k3 4 rfl hc n r w a9 a7 h A j F D f K q.1 c y z v a4};{rcases I with I|I;{exact _k3 5 rfl hc n p x r w P a7 h j F D u c I z a4};{rcases E with E|E;{exact _k3 6 rfl hc n p x r w h A F D f K E q.1 u c z a4};{rcases B with B|B;{exact _k3 7 rfl hc n p x r w h A j D c4 f E.2 u c B y I z};{exact _k3 8 rfl hc n p x r w h A j D f E.2 q.1 u c B I z}}}}}};{exact _k3 9 rfl hc n p x r b1 h V A j f K q.1 q.2 u c G}}}}}};{rcases J with J|J;{exact _k1 18 rfl N J};{rcases u with u|u|u;{exact _k2 20 rfl u v b9};{rcases K with K|K;{rcases f with f|f|f;{rcases c with c|c|c;{exact _k3 10 rfl hc n p r w Q h V j f c J v G};{exact _k3 11 rfl hc n p r w Q h V j f c J v G};{exact _k3 12 rfl hc n p r w Q h V A j f q.1 c J v G}};{exact _k3 13 rfl p x V D f u a1 z};{exact _k3 14 rfl hc n p L a0 h V D a2 f K q.2 u a1 z v G}};{exact _k3 15 rfl hc n p x r w a0 h F D a2 K q.1 u z J G}};{rcases c with c|c|c;{exact _k3 16 rfl hc n r w Q h j F u c J v G};{rcases K with K|K;{rcases f with f|f|f;{exact _k3 17 rfl hc n p r w h V j D f c z J v G};{exact _k3 18 rfl hc n p x r w h V j F f K u c J};{exact _k3 19 rfl hc n p r h V j D f K u c z J v G}};{exact _k3 20 rfl hc n p x r w h F D K q.1 u c z J G}};{rcases f with f|f|f;{exact _k3 21 rfl hc n r w h A j F f q.1 u c J v G};{rcases y with y|y|y;{exact _k3 2 rfl y v b9};{exact _k3 22 rfl hc n p x r w h A j F f q.1 u c y G};{rcases a4 with a4|a4;{exact _k3 23 rfl hc n p r w a9 a7 h A j F D f q.1 c y z v a4};{rcases I with I|I;{exact _k3 24 rfl hc n p x r w a7 h j F D q.1 u c I z a4};{rcases E with E|E;{exact _k3 25 rfl hc n p x r w h A j D f E q.1 u c I z a4};{rcases B with B|B;{exact _k3 7 rfl hc n p x r w h A j D c4 f E.2 u c B y I z};{exact _k3 26 rfl hc n p x r w h A j D f E.2 u c B I z a4}}}}}};{exact _k3 27 rfl hc n p x r b1 h V A j f q.1 u c J G}}}}};{exact _k2 0 rfl D N a1 z}};{rcases b0 with b0|b0;{exact _k3 28 rfl hc n L Q a7 h j F b0 q.1 q.2 a1 v G};{rcases K with K|K;{exact _k3 29 rfl hc n L M h F D b0 K q.1 q.2 a1 z v G};{rcases u with u|u|u;{exact _k2 20 rfl u v b9};{exact _k3 30 rfl hc n L h F D b0 K q.1 q.2 u a1 z v G};{rcases c with c|c|c;{exact _k3 31 rfl hc n L c8 h j f2 D q.1 q.2 u c a1 z G};{exact _k4 0 rfl hc n p x r w h F D b0 K q.1 u c z G};{rcases y with y|y|y;{exact _k3 2 rfl y v b9};{exact _k4 1 rfl hc n p x r w h F b0 K q.1 u y G};{rcases a4 with a4|a4;{exact _k4 2 rfl hc n p x r w a7 h F D b0 K q.1 u z a4};{rcases I with I|I;{exact _k3 5 rfl hc n p x r w P a7 h j F D u c I z a4};{rcases f with f|f|f;{exact _k4 3 rfl hc n p x r w P h A j D f u c I z G a4};{rcases E with E|E;{exact _k4 4 rfl hc n p x r w h A j F D f E q.1 u c z a4};{rcases B with B|B;{exact _k3 7 rfl hc n p x r w h A j D c4 f E.2 u c B y I z};{exact _k3 8 rfl hc n p x r w h A j D f E.2 q.1 u c B I z}}};{exact _k4 5 rfl hc n p x r w b1 a7 h A j D f u c I z a4}}}}}}}}}};{rcases O with O|O;{exact _k4 6 rfl hc p x r w a0 c8 j D c0 a2 O z b7 b9};{exact _k4 7 rfl hc p x r a0 M j D c0 a2 O q.1 z b7 G b9}}}}}
    ·{rcases c with c|c|c;{exact _k4 8 rfl hc n L w Q M h j F U c z v G};{exact _k4 9 rfl hc n L w Q M h j F U c z v G};{rcases f with f|f|f;{exact _k4 10 rfl hc n p L w P Q h V A j U f c z v G};{rcases d8 with d8|d8;{exact _k4 11 rfl hc n x L w P Q h A j F U f d8 c z v G};{rcases I with I|I;{exact _k4 12 rfl hc n L w P Q M h j F U c I z v G};{rcases y with y|y|y;{rcases d1 with d1|d1;{exact _k4 13 rfl hc x r L w Q a0 a8 A j c0 a2 f y I d1};{rcases d7 with d7|d7;{rcases q with q|q|q;{exact _k1 3 rfl p q v};{rcases B with B|B;{exact _k4 14 rfl hc p x L d2 a0 a7 M j c0 a2 q.1 B y I d1 d7};{exact _k4 15 rfl hc p x L d2 a0 M j c0 a2 q.1 B y I d1 d7}};{rcases c6 with c6|c6;{rcases d6 with d6|d6;{rcases c5 with c5|c5;{exact _k4 16 rfl q.1 c5};{exact _k4 17 rfl q.1 c5 d6}};{rcases e5 with e5|e5;{rcases E with E|E;{exact _k4 18 rfl hc p x L w Q a0 a8 A j F a2 f E c y e5 d6};{rcases B with B|B;{exact _k4 19 rfl hc p r a0 h a8 A j a2 f E.2 q.2 c B y v G};{rcases d5 with d5|d5;{rcases e4 with e4|e4;{rcases e9 with e9|e9;{exact _k4 20 rfl p x a0 M E.1 q.2 B G d5 e9};{exact _k4 21 rfl hc p r w Q b5 M h A j f E.2 c y v e4 e9}};{exact _k4 22 rfl p x r M D E.1 q.2 B d5 e4 c6}};{exact _k4 23 rfl hc p r w h a8 A j f E.2 c B y v G d5}}}};{exact _k4 24 rfl hc p x r w Q M h a8 j F c y G e5 d6}}};{exact _k4 25 rfl hc L w Q a0 j U c0 a2 y v c6}}};{exact _k4 26 rfl hc p x L w Q a0 M A j c0 a2 f y d1 d7}}};{exact _k4 27 rfl p d8 y};{rcases q with q|q|q;{exact _k1 3 rfl p q v};{rcases a4 with a4|a4;{exact _k4 28 rfl hc n x P a9 b5 h A j U c4 f q.2 c y I z a4};{rcases E with E|E;{rcases O with O|O;{exact _k4 29 rfl hc n p r P a9 b5 h A j f O E q.2 c y I v};{exact _k4 30 rfl hc n p r P a9 b5 h A j f O E q.2 c y I v}};{rcases B with B|B;{exact _k4 31 rfl p d2 E.2 q.1 B v a4};{exact _k5 0 rfl hc n p r a9 b5 h A j f E.2 q.1 q.2 c B y I v}}}};{rcases d0 with d0|d0;{exact _k5 1 rfl hc n x r w a9 a7 h A j f q.1 c y I v G d0};{rcases O with O|O;{rcases E with E|E;{exact _k5 2 rfl hc n p r w a9 b5 h A j f O E q.1 c y v d0};{exact _k5 3 rfl hc n p r w a9 b5 h A j f O E.2 q.1 c y v d0}};{rcases E with E|E;{exact _k5 4 rfl hc n p r w a9 b5 h A j f O E q.1 c y v d0};{rcases B with B|B;{rcases e8 with e8|e8;{exact _k5 5 rfl hc n p r a9 h A j D f E.2 q.2 c B y v G e8};{exact _k5 6 rfl hc n p a9 h A j F U f E.2 c B y v e8}};{rcases c6 with c6|c6;{rcases d4 with d4|d4;{rcases e6 with e6|e6;{rcases f0 with f0|f0;{exact _k5 7 rfl hc p r a9 h A j D f O q.2 c B y v G d4 f0};{exact _k5 8 rfl hc n p L w b5 h A j U f E.2 c B y v e6 f0}};{exact _k5 9 rfl hc p r a9 h A j D f O q.2 c B y v d4 c6 e6}};{exact _k5 10 rfl hc n p r w a9 h A j f E.2 c B y v G d4}};{exact _k5 11 rfl hc n p r w a9 b5 h A j U f E.2 c B y v c6}}}}}}}}}};{exact _k5 12 rfl hc n L Q a7 M h A j F U f c z v a6}}}
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
