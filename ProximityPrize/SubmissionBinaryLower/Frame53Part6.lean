import ProximityPrize.SubmissionBinaryLower.FarkasCore
-- certificate form after dadon's public ticket f742c3a6
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
noncomputable section
private noncomputable def r0:FQ.R:=FQ.R.le (.add (.add (.sub (.add (.add (.sub (.add (.add (.sub (.sub (.mul 41 (.v 0)) (.mul 8 (.v 1))) (.mul 39 (.v 2))) (.mul 8 (.v 3))) (.mul 19 (.v 4))) (.mul 5 (.v 5))) (.mul 6 (.v 6))) (.mul 137 (.v 7))) (.mul 14 (.v 8))) (.mul 6 (.v 9))) (.mul 3 (.v 13))) (.k (-1))
private noncomputable def r1:FQ.R:=FQ.R.le (.k 0) (.v 7)
private noncomputable def r2:FQ.R:=FQ.R.le (.k 0) (.v 8)
private noncomputable def r3:FQ.R:=FQ.R.le (.k 0) (.sub (.v 7) (.v 8))
private noncomputable def r4:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 7)) (.v 15))
private noncomputable def r5:FQ.R:=FQ.R.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def r6:FQ.R:=FQ.R.le (.k 0) (.v 11)
private noncomputable def r7:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 11))
private noncomputable def r8:FQ.R:=FQ.R.le (.k 0) (.add (.mul (-2) (.v 4)) (.v 5))
private noncomputable def r9:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 4))) (.v 5))
private noncomputable def r10:FQ.R:=FQ.R.le (.k 0) (.v 14)
private noncomputable def r11:FQ.R:=FQ.R.le (.k 0) (.v 3)
private noncomputable def r12:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.mul 2 (.v 4))) (.mul 3 (.v 5))) (.v 7))
private noncomputable def r13:FQ.R:=FQ.R.le (.k 0) (.v 6)
private noncomputable def r14:FQ.R:=FQ.R.le (.k 0) (.v 16)
private noncomputable def r15:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 14))) (.v 16))
private noncomputable def r16:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 16))
private noncomputable def r17:FQ.R:=FQ.R.le (.k 0) (.v 9)
private noncomputable def r18:FQ.R:=FQ.R.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 12))
private noncomputable def r19:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 10))) (.v 15)) (.v 17))
private noncomputable def r20:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 12))) (.v 17))
private noncomputable def r21:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 5))
private noncomputable def r22:FQ.R:=FQ.R.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 10))) (.v 16))
private noncomputable def r23:FQ.R:=FQ.R.le (.k 0) (.add (.v 0) (.mul 2 (.v 7)))
private noncomputable def r24:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k 1) (.mul 2 (.v 4))) (.v 7))
private noncomputable def r25:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 2))) (.mul 3 (.v 3))) (.mul 6 (.v 4))) (.mul 2 (.v 5))) (.v 6)) (.mul 50 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def r26:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.neg (.v 0)) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.mul 2 (.v 18)))
private noncomputable def r27:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.mul 2 (.v 18)))
private noncomputable def r28:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.v 0) (.mul 2 (.v 2))) (.v 3)) (.mul 2 (.v 4))) (.v 6)) (.mul 6 (.v 7))) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 13)))
private noncomputable def r29:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 7 (.v 0)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 3 (.v 5))) (.mul 25 (.v 7))) (.mul 3 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 13)))
private noncomputable def r30:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.k 1) (.v 9)) (.v 13)) (.v 14))
private noncomputable def r31:FQ.R:=FQ.R.le (.k 0) (.neg (.v 2))
private noncomputable def r32:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.v 1) (.mul 2 (.v 2))) (.v 5))
private noncomputable def r33:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.v 3) (.mul 3 (.v 7))) (.v 17))
private noncomputable def r34:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 15)) (.mul 4 (.v 16))) (.v 17))
private noncomputable def r35:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 4))) (.mul 3 (.v 5))) (.mul 2 (.v 7))) (.mul 2 (.v 16))) (.v 17))
private noncomputable def r36:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 16))) (.v 17))
private noncomputable def r37:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 15)) (.mul 4 (.v 16))) (.v 17))
private noncomputable def r38:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 1)) (.mul 2 (.v 7)))
private noncomputable def r39:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 1)) (.v 5)) (.mul 2 (.v 7))) (.mul 2 (.v 14))) (.mul 2 (.v 16)))
private noncomputable def r40:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 14))) (.mul 3 (.v 16)))
private noncomputable def r41:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.add (.sub (.v 3) (.v 5)) (.v 7)) (.mul 2 (.v 10))) (.mul 2 (.v 14))) (.v 16))
private noncomputable def r42:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 3)) (.v 5)) (.v 7)) (.mul 2 (.v 10))) (.mul 2 (.v 14))) (.v 16))
private noncomputable def r43:FQ.R:=FQ.R.le (.k 0) (.neg (.v 15))
private noncomputable def r44:FQ.R:=FQ.R.le (.k 0) (.neg (.v 14))
private noncomputable def r45:FQ.R:=FQ.R.le (.k 0) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def r46:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 14))
private noncomputable def r47:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-1)) (.mul 2 (.v 4))) (.v 5))
private noncomputable def r48:FQ.R:=FQ.R.le (.k 0) (.neg (.v 8))
private noncomputable def r49:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 3))
private noncomputable def r50:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.k (-1)) (.v 0)) (.mul 2 (.v 7))) (.v 16))
private noncomputable def r51:FQ.R:=FQ.R.le (.k 0) (.neg (.v 8))
private noncomputable def r52:FQ.R:=FQ.R.le (.k 0) (.neg (.v 16))
private noncomputable def r53:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.k (-1)) (.v 0)) (.mul 2 (.v 7))) (.v 16))
private noncomputable def r54:FQ.R:=FQ.R.le (.k 0) (.neg (.v 8))
private noncomputable def r55:FQ.R:=FQ.R.le (.k 0) (.neg (.v 3))
private noncomputable def r56:FQ.R:=FQ.R.le (.k 0) (.add (.k (-2)) (.v 3))
private noncomputable def r57:FQ.R:=FQ.R.le (.k 0) (.add (.k 1) (.v 0))
private noncomputable def r58:FQ.R:=FQ.R.le (.k 0) (.v 10)
private noncomputable def r59:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.v 3) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r60:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-2)) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r61:FQ.R:=FQ.R.le (.k 0) (.neg (.v 2))
private noncomputable def r62:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 9)) (.v 10))
private noncomputable def r63:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 12)) (.v 14))
private noncomputable def r64:FQ.R:=FQ.R.le (.k 0) (.neg (.v 2))
private noncomputable def r65:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.mul (-4) (.v 2)) (.mul 4 (.v 9))) (.v 17))
private noncomputable def r66:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.mul (-4) (.v 2)) (.mul 2 (.v 4))) (.v 5)) (.mul 4 (.v 12)))
private noncomputable def r67:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 10))) (.mul 2 (.v 14)))
private noncomputable def r68:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 7))) (.mul 4 (.v 10))) (.mul 8 (.v 14))) (.mul 2 (.v 15))) (.v 16))
private noncomputable def r69:FQ.R:=FQ.R.le (.k 0) (.add (.add (.add (.v 1) (.v 5)) (.mul 2 (.v 12))) (.mul 2 (.v 14)))
private noncomputable def r70:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 12))) (.mul 2 (.v 14)))
private noncomputable def r71:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 10))) (.mul 4 (.v 11)))
private noncomputable def r72:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.v 0) (.v 1)) (.v 5)) (.mul 4 (.v 11))) (.mul 2 (.v 14)))
private noncomputable def r73:FQ.R:=FQ.R.le (.k 0) (.neg (.v 14))
private noncomputable def r74:FQ.R:=FQ.R.le (.k 0) (.neg (.v 9))
private noncomputable def r75:FQ.R:=FQ.R.le (.k 0) (.sub (.k (-2)) (.v 13))
private noncomputable def r76:FQ.R:=FQ.R.le (.k 0) (.v 13)
private noncomputable def r77:FQ.R:=FQ.R.le (.k 0) (.neg (.v 2))
private noncomputable def r78:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 2))
private noncomputable def r79:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-1)) (.v 9)) (.v 14))
private noncomputable def r80:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-1)) (.v 9)) (.v 14))
private noncomputable def r81:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.v 9) (.v 13)) (.v 14))
private noncomputable def r82:FQ.R:=FQ.R.le (.k 0) (.sub (.k (-1)) (.v 4))
private noncomputable def r83:FQ.R:=FQ.R.le (.k 0) (.v 4)
private noncomputable def r84:FQ.R:=FQ.R.le (.k 0) (.neg (.v 5))
private noncomputable def r85:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 5))
private noncomputable def r86:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 2)) (.v 4))
private noncomputable def r87:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-1)) (.v 2)) (.v 4))
private noncomputable def r88:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 10)) (.v 12))
private noncomputable def r89:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-4)) (.v 10)) (.v 12))
private noncomputable def r90:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 3)) (.v 6))
private noncomputable def r91:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-2)) (.v 3)) (.v 6))
private noncomputable def r92:FQ.R:=FQ.R.le (.k 0) (.sub (.k (-2)) (.v 0))
private noncomputable def r93:FQ.R:=FQ.R.le (.k 0) (.v 0)
private noncomputable def r94:FQ.R:=FQ.R.le (.k 0) (.neg (.v 14))
private noncomputable def r95:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 14))
private noncomputable def r96:FQ.R:=FQ.R.le (.k 0) (.neg (.v 0))
private noncomputable def r97:FQ.R:=FQ.R.le (.k 0) (.add (.k (-2)) (.v 0))
private noncomputable def r98:FQ.R:=FQ.R.le (.k 0) (.neg (.v 4))
private noncomputable def r99:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 4))
private noncomputable def r100:FQ.R:=FQ.R.le (.k 0) (.neg (.v 7))
private noncomputable def r101:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 7))
private noncomputable def r102:FQ.R:=FQ.R.le (.k 0) (.neg (.v 16))
private noncomputable def r103:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 16))
private noncomputable def r104:FQ.R:=FQ.R.le (.k 0) (.neg (.v 8))
private noncomputable def r105:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 8))
private noncomputable def r106:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-2)) (.v 0)) (.mul 2 (.v 7)))
private noncomputable def r107:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 0)) (.mul 2 (.v 7)))
private noncomputable def r108:FQ.R:=FQ.R.le (.k 0) (.sub (.neg (.v 0)) (.mul 2 (.v 7)))
private noncomputable def r109:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k (-2)) (.v 0)) (.mul 2 (.v 7)))
private noncomputable def r110:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.k (-2)) (.v 0)) (.mul 2 (.v 12)))
private noncomputable def r111:FQ.R:=FQ.R.le (.k 0) (.add (.v 0) (.mul 2 (.v 12)))
private noncomputable def r112:FQ.R:=FQ.R.le (.k 0) (.neg (.v 13))
private noncomputable def r113:FQ.R:=FQ.R.le (.k 0) (.add (.k (-2)) (.v 13))
private noncomputable def r114:FQ.R:=FQ.R.le (.k 0) (.mul (-2) (.v 4))
private noncomputable def r115:FQ.R:=FQ.R.le (.k 0) (.add (.k (-2)) (.mul 2 (.v 4)))
private noncomputable def r116:FQ.R:=FQ.R.le (.k 0) (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def r117:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.k (-2)) (.v 3)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def r118:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.mul (-2) (.v 2)) (.v 3)) (.v 6))
private noncomputable def r119:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.k (-2)) (.mul 2 (.v 2))) (.v 3)) (.v 6))
private noncomputable def r120:FQ.R:=FQ.R.le (.k 0) (.neg (.v 18))
private noncomputable def r121:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 18))
private noncomputable def r122:FQ.R:=FQ.R.le (.k 0) (.sub (.k (-1)) (.v 10))
private noncomputable def r123:FQ.R:=FQ.R.le (.k 0) (.v 10)
private noncomputable def r124:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.k 2) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r125:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-4)) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r126:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-2)) (.mul 2 (.v 3))) (.v 13))
private noncomputable def r127:FQ.R:=FQ.R.le (.k 0) (.add (.mul (-2) (.v 3)) (.v 13))
private noncomputable def r128:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.k (-4)) (.v 10)) (.v 12)) (.mul 4 (.v 14)))
private noncomputable def r129:FQ.R:=FQ.R.le (.k 0) (.add (.add (.neg (.v 10)) (.v 12)) (.mul 4 (.v 14)))
private noncomputable abbrev C0:List FQ.C:=[⟨[r0,r3,r11,r12,r13,r14,r16,r21,r24,r29,r77,r82],[2,19,11,1,12,61,61,4,57,3,80,86]⟩,⟨[r0,r1,r3,r11,r12,r13,r14,r16,r21,r29,r77,r83],[2,57,19,11,1,12,61,61,4,3,80,28]⟩,⟨[r61,r78],[1,1]⟩,⟨[r64,r78],[1,1]⟩,⟨[r0,r3,r4,r5,r9,r12,r13,r16,r17,r21,r22,r29,r62,r78,r82],[2,19,176,176,333,112,12,61,244,4,61,3,244,164,416]⟩,⟨[r0,r3,r4,r9,r10,r12,r13,r16,r19,r21,r23,r30,r36,r62,r65,r79,r83],[4,56,24,57,244,23,24,110,24,32,54,12,55,96,31,232,8]⟩,⟨[r31,r78],[1,1]⟩,⟨[r0,r1,r3,r13,r17,r21,r23,r30,r36,r38,r65,r78,r80,r86,r102],[1,11,14,6,38,5,41,3,8,3,8,2,3,19,16]⟩,⟨[r4,r9,r32,r38,r43,r87],[2,1,1,1,2,2]⟩,⟨[r17,r44,r80],[1,1,1]⟩,⟨[r0,r1,r3,r13,r17,r21,r23,r30,r36,r46,r47,r65,r78,r86,r102],[1,17,14,6,35,8,41,3,8,3,3,8,2,25,16]⟩,⟨[r9,r32,r38,r87,r100],[1,1,1,2,2]⟩,⟨[r0,r4,r9,r13,r14,r16,r17,r19,r30,r32,r36,r38,r62,r80,r83,r101,r104],[2,16,17,12,50,82,76,16,6,7,16,23,64,6,4,32,28]⟩,⟨[r54,r105],[1,1]⟩,⟨[r4,r5,r17,r22,r55,r62,r78,r102],[2,2,4,1,2,4,4,1]⟩,⟨[r0,r3,r4,r7,r13,r17,r19,r21,r30,r36,r46,r47,r56,r65,r71,r83,r101,r102],[4,56,164,656,24,232,164,32,12,219,12,12,141,55,164,100,655,438]⟩,⟨[r0,r3,r4,r7,r12,r13,r17,r19,r29,r36,r38,r46,r47,r62,r72,r83,r101,r102],[2,19,18,244,8,12,72,18,3,18,65,122,36,72,61,114,250,36]⟩,⟨[r0,r3,r4,r9,r13,r17,r19,r30,r32,r36,r38,r57,r62,r80,r83,r101,r102],[2,28,16,17,12,76,16,6,7,16,23,82,64,6,4,168,32]⟩,⟨[r17,r58,r62,r78],[1,1,1,1]⟩,⟨[r0,r3,r4,r9,r13,r16,r17,r19,r30,r32,r36,r38,r62,r65,r80,r83,r103],[2,28,12,17,12,82,76,12,6,7,16,23,48,4,6,4,50]⟩,⟨[r0,r3,r4,r5,r12,r13,r16,r17,r25,r28,r30,r36,r39,r65,r80,r83],[30,268,256,256,8,256,692,912,33,43,4,106,240,106,484,302]⟩,⟨[r0,r1,r3,r8,r10,r13,r16,r17,r21,r23,r36,r65,r78,r81,r86],[1,17,14,3,3,6,16,35,8,25,8,8,2,3,25]⟩,⟨[r9,r12,r16,r17,r36,r65,r87,r96,r100],[3,1,2,4,1,1,4,2,8]⟩,⟨[r0,r3,r4,r14,r16,r17,r19,r21,r22,r25,r29,r36,r62,r83,r90,r101],[4,32,12,40,77,100,12,8,13,3,6,12,100,34,27,12]⟩,⟨[r4,r5,r12,r13,r83,r84,r91],[1,1,1,1,2,3,1]⟩,⟨[r4,r43,r101],[1,1,1]⟩,⟨[r0,r3,r4,r7,r10,r12,r13,r16,r17,r19,r21,r36,r45,r62,r71,r81,r85,r101],[4,56,73,72,12,5,24,146,232,73,32,73,43,220,18,12,40,121]⟩,⟨[r0,r3,r4,r7,r10,r12,r13,r16,r17,r19,r21,r36,r45,r62,r72,r81,r85,r101],[8,112,137,216,132,73,48,274,572,137,118,137,149,548,54,24,62,305]⟩,⟨[r0,r4,r7,r9,r12,r13,r16,r17,r19,r21,r36,r46,r51,r65,r71,r81,r83,r101],[4,18,72,3,5,24,146,232,18,32,73,12,56,55,18,12,80,122]⟩,⟨[r0,r3,r4,r7,r13,r17,r19,r21,r36,r46,r47,r52,r65,r71,r81,r83,r91,r101],[4,56,164,656,165,232,164,32,219,12,12,438,55,164,12,100,141,655]⟩,⟨[r0,r3,r4,r7,r9,r12,r13,r17,r19,r21,r36,r46,r53,r65,r71,r81,r83,r101],[4,56,18,72,3,5,24,232,18,32,73,12,146,55,18,12,80,66]⟩,⟨[r0,r3,r7,r9,r12,r13,r16,r17,r21,r36,r46,r65,r72,r81,r83,r101],[8,112,216,87,73,48,274,572,118,137,132,137,54,24,124,168]⟩]
private theorem H0:FQ.allOkB 65536 19 C0=true:=by decide +kernel
private noncomputable abbrev C1:List FQ.C:=[⟨[r0,r1,r3,r9,r10,r12,r13,r16,r17,r21,r36,r65,r81,r83,r97],[4,84,56,57,12,23,24,110,232,32,55,55,12,8,54]⟩,⟨[r0,r3,r4,r9,r10,r13,r15,r16,r19,r22,r28,r29,r30,r37,r62,r65,r75],[8,44,58,34,120,58,21,206,4,11,10,16,204,54,60,50,232]⟩,⟨[r0,r3,r4,r9,r12,r13,r16,r17,r21,r37,r65,r76,r78,r82,r118],[4,56,41,111,41,97,164,188,32,41,41,12,90,64,73]⟩,⟨[r0,r1,r3,r4,r12,r13,r16,r17,r21,r37,r65,r76,r78,r83,r118],[4,37,56,41,4,60,164,188,32,41,41,12,16,84,36]⟩,⟨[r0,r3,r4,r5,r9,r12,r16,r17,r21,r22,r29,r62,r78,r82,r119],[2,19,164,164,297,100,61,244,4,61,3,244,140,368,12]⟩,⟨[r0,r3,r4,r9,r12,r13,r16,r17,r21,r22,r37,r62,r65,r76,r83,r119],[14,196,121,51,31,47,574,928,112,90,121,360,121,42,226,37]⟩,⟨[r0,r4,r5,r9,r12,r13,r16,r17,r18,r21,r22,r29,r62,r66,r78,r104],[2,1,1,8,8,12,9,36,52,4,9,3,36,13,8,19]⟩,⟨[r0,r3,r4,r5,r9,r16,r17,r18,r21,r22,r25,r28,r62,r66,r78,r90],[40,264,516,516,39,192,768,68,320,192,88,60,768,17,516,388]⟩,⟨[r0,r3,r4,r5,r12,r13,r18,r28,r38,r66,r78,r84,r91],[8,88,155,155,15,127,316,12,64,79,28,6,67]⟩,⟨[r3,r4,r43,r105],[1,1,1,1]⟩,⟨[r4,r5,r12,r13,r45,r84,r91],[1,1,1,1,1,2,1]⟩,⟨[r0,r3,r4,r5,r9,r12,r13,r16,r17,r18,r22,r30,r39,r46,r62,r66,r91],[12,168,131,131,128,75,131,248,260,244,56,36,96,228,224,61,59]⟩,⟨[r0,r3,r4,r5,r9,r12,r13,r15,r16,r17,r18,r21,r22,r30,r62,r66,r85],[12,168,72,72,12,10,72,9,44,248,448,96,53,36,212,112,112]⟩,⟨[r0,r3,r4,r5,r9,r12,r13,r15,r16,r20,r21,r29,r36,r63,r78,r82],[2,19,176,176,272,51,12,61,61,61,4,3,61,244,164,416]⟩,⟨[r0,r1,r10,r12,r13,r16,r17,r18,r21,r28,r36,r51,r63,r65,r78,r83],[2,2,49,2,15,30,60,49,16,3,15,22,49,15,5,36]⟩,⟨[r0,r3,r4,r10,r12,r13,r17,r18,r21,r28,r36,r43,r52,r63,r65,r78,r83],[2,22,50,79,2,15,60,79,16,3,15,50,30,79,15,35,36]⟩,⟨[r0,r3,r4,r5,r8,r14,r16,r17,r29,r36,r65,r78,r83,r90,r112],[1,8,5,5,1,7,27,38,2,10,10,5,13,6,1]⟩,⟨[r0,r3,r4,r5,r10,r12,r13,r17,r18,r21,r28,r36,r45,r52,r63,r65,r91],[8,88,131,131,316,44,131,100,316,64,12,25,108,50,316,25,71]⟩,⟨[r0,r3,r4,r5,r13,r17,r18,r21,r28,r36,r46,r47,r52,r63,r65,r78,r83],[2,22,42,42,15,52,79,16,3,13,79,6,26,79,13,27,44]⟩,⟨[r0,r3,r4,r5,r10,r12,r13,r14,r17,r18,r21,r30,r36,r53,r63,r65,r83],[1,14,6,6,22,1,6,4,39,19,8,3,9,22,19,9,21]⟩,⟨[r4,r16,r17,r37,r43,r65,r78,r96],[12,4,4,1,11,1,4,4]⟩,⟨[r0,r3,r4,r9,r10,r13,r15,r16,r21,r28,r30,r37,r43,r59,r65,r79],[2,26,13,18,68,13,12,81,16,1,4,27,1,15,27,112]⟩,⟨[r0,r3,r4,r9,r12,r13,r17,r18,r20,r21,r28,r30,r37,r43,r59,r63,r80],[8,104,52,120,48,52,464,324,27,64,4,16,27,133,108,432,448]⟩,⟨[r0,r1,r2,r9,r12,r13,r21,r28,r37,r43,r59,r65,r82,r97,r112],[6,235,38,645,221,97,48,61,52,156,208,52,856,185,104]⟩,⟨[r0,r1,r3,r4,r10,r13,r16,r17,r21,r22,r37,r63,r65,r81,r83,r88,r97,r116],[4,20,56,36,88,18,163,156,32,19,36,76,36,12,76,76,1,6]⟩,⟨[r4,r9,r12,r13,r43,r117],[1,1,1,1,1,1]⟩,⟨[r0,r1,r3,r4,r9,r13,r16,r17,r21,r37,r40,r59,r65,r81,r97,r112],[4,101,56,23,38,24,113,144,32,55,25,32,55,100,51,88]⟩,⟨[r0,r1,r3,r4,r9,r13,r15,r16,r17,r18,r21,r37,r42,r65,r67,r81,r89,r112],[4,31,56,55,4,24,24,160,8,4,32,55,36,55,34,236,4,224]⟩,⟨[r0,r3,r4,r9,r13,r16,r17,r18,r21,r37,r42,r43,r59,r65,r68,r81,r89,r112],[4,56,24,22,24,96,80,68,32,55,50,19,66,55,8,164,68,152]⟩,⟨[r0,r3,r4,r6,r7,r10,r13,r15,r16,r21,r29,r30,r37,r45,r59,r65,r79],[2,25,11,1,1,64,12,11,75,12,1,4,25,17,14,25,104]⟩,⟨[r0,r3,r4,r6,r7,r13,r15,r16,r17,r21,r37,r44,r45,r59,r65,r78,r81],[16,224,93,7,7,96,100,656,932,128,221,352,152,128,221,4,48]⟩,⟨[r0,r3,r5,r6,r7,r9,r12,r13,r17,r18,r20,r21,r28,r30,r37,r46,r59,r63],[8,104,81,52,52,120,48,52,16,324,27,64,4,16,27,448,108,432]⟩]
private theorem H1:FQ.allOkB 131072 19 C1=true:=by decide +kernel
private noncomputable abbrev C2:List FQ.C:=[⟨[r0,r1,r3,r4,r9,r10,r13,r15,r16,r21,r22,r28,r60,r63,r78,r88],[6,22,66,167,48,280,45,33,237,48,103,9,167,412,100,412]⟩,⟨[r0,r2,r4,r9,r10,r13,r16,r18,r21,r28,r37,r40,r43,r63,r65,r110,r112],[4,8,76,6,16,56,77,58,32,32,26,9,50,52,26,3,52]⟩,⟨[r0,r3,r4,r5,r11,r13,r16,r17,r21,r28,r37,r40,r44,r45,r60,r65],[2,22,36,2,21,15,79,104,16,3,26,11,44,16,8,26]⟩,⟨[r0,r3,r4,r5,r9,r11,r13,r18,r20,r21,r28,r37,r40,r46,r60,r63],[8,88,144,87,64,84,60,316,25,64,12,25,44,240,32,416]⟩,⟨[r0,r3,r4,r5,r9,r11,r13,r16,r17,r18,r21,r28,r37,r38,r42,r63,r65,r89],[6,66,103,58,48,58,45,161,180,76,1,9,45,47,19,38,45,38]⟩,⟨[r0,r1,r12,r13,r17,r18,r21,r30,r39,r42,r51,r63,r67,r89,r112,r116],[2,18,10,10,4,82,1,8,15,30,28,80,29,2,2,2]⟩,⟨[r0,r9,r12,r13,r17,r18,r21,r30,r39,r42,r51,r63,r67,r89,r112,r117],[2,18,28,28,4,82,1,8,15,30,28,80,29,2,2,16]⟩,⟨[r4,r11,r52,r60],[1,1,1,1]⟩,⟨[r0,r3,r4,r9,r13,r15,r17,r20,r30,r32,r37,r39,r42,r53,r63,r67,r89,r112],[2,28,12,2,12,12,4,12,8,16,12,32,18,82,46,17,2,2]⟩,⟨[r0,r1,r4,r8,r11,r13,r16,r17,r18,r28,r37,r39,r42,r51,r65,r68,r73,r89],[10,138,184,14,81,75,363,360,32,15,90,80,110,110,90,47,436,32]⟩,⟨[r0,r4,r8,r11,r13,r16,r18,r28,r29,r32,r39,r42,r51,r68,r74,r89,r112],[14,94,18,68,119,436,26,35,11,227,295,107,93,47,100,26,50]⟩,⟨[r0,r3,r4,r5,r9,r11,r13,r15,r28,r32,r37,r39,r42,r53,r65,r68,r112],[4,36,56,26,2,22,34,7,10,60,4,92,26,154,4,13,8]⟩,⟨[r0,r1,r3,r4,r9,r10,r11,r13,r15,r21,r28,r37,r63,r65,r78,r111,r112],[18,1952,154,22,122,1026,95,157,88,144,49,22,1378,22,574,689,44]⟩,⟨[r0,r10,r13,r15,r16,r18,r20,r21,r25,r30,r36,r51,r63,r66,r78,r79],[2,11,13,10,16,51,13,16,1,6,13,26,39,16,13,6]⟩,⟨[r0,r4,r5,r9,r12,r13,r16,r17,r18,r20,r29,r36,r51,r63,r78,r80,r112],[4,18,18,35,13,24,58,158,50,29,8,29,32,166,26,166,4]⟩,⟨[r0,r8,r13,r15,r16,r18,r20,r21,r25,r36,r51,r63,r66,r78,r81,r112],[8,11,52,40,64,204,52,64,4,52,104,112,75,52,48,24]⟩,⟨[r0,r4,r5,r10,r13,r15,r18,r20,r21,r25,r30,r36,r48,r52,r66,r78,r79],[12,8,8,52,100,5,72,12,96,28,36,12,112,19,30,20,36]⟩,⟨[r0,r3,r4,r10,r12,r13,r18,r20,r21,r30,r36,r43,r52,r63,r66,r78,r79],[4,56,196,164,25,24,164,57,32,12,57,196,114,140,63,172,12]⟩,⟨[r0,r3,r4,r5,r21,r25,r29,r45,r49,r78,r90,r98],[30,163,228,228,60,61,45,77,208,20,241,130]⟩,⟨[r4,r5,r12,r13,r45,r91,r98],[1,1,1,1,3,1,4]⟩,⟨[r0,r3,r4,r5,r8,r10,r13,r18,r20,r21,r30,r36,r49,r52,r63,r79,r99],[2,28,21,21,6,122,12,82,7,16,6,7,9,14,110,6,50]⟩,⟨[r0,r3,r4,r5,r9,r12,r13,r18,r20,r21,r30,r36,r46,r52,r63,r78,r79],[4,56,196,196,63,25,24,164,57,32,12,57,416,114,392,172,12]⟩,⟨[r0,r3,r4,r5,r9,r10,r12,r13,r14,r15,r20,r21,r30,r36,r50,r66,r79],[4,56,24,24,6,16,23,24,56,2,55,32,12,55,164,55,12]⟩,⟨[r0,r3,r4,r5,r9,r12,r13,r17,r18,r20,r21,r28,r36,r52,r63,r78,r80],[2,22,86,86,27,11,15,175,79,24,16,3,24,48,175,71,175]⟩,⟨[r0,r8,r11,r13,r15,r18,r20,r21,r25,r36,r48,r52,r66,r78,r81,r112],[40,33,32,316,60,500,60,320,76,60,408,60,185,60,240,120]⟩,⟨[r0,r3,r8,r10,r12,r13,r18,r20,r21,r36,r52,r66,r78,r81,r100,r112],[4,56,35,24,25,24,164,57,32,57,114,98,172,24,196,12]⟩,⟨[r0,r3,r4,r5,r10,r18,r20,r21,r25,r36,r45,r49,r52,r63,r81,r90,r112],[8,72,69,69,88,28,3,64,20,3,16,69,6,40,48,68,24]⟩,⟨[r0,r3,r4,r5,r10,r12,r13,r18,r20,r21,r36,r45,r52,r63,r81,r91,r112],[4,56,67,67,244,25,67,164,14,32,14,63,28,220,24,43,12]⟩,⟨[r0,r3,r4,r5,r9,r12,r13,r18,r20,r21,r36,r46,r52,r63,r78,r81,r112],[4,56,196,196,63,25,24,164,57,32,57,416,114,392,172,24,12]⟩,⟨[r0,r3,r4,r5,r9,r10,r12,r13,r14,r15,r20,r21,r36,r50,r66,r81,r112],[4,56,24,24,6,16,23,24,56,2,55,32,55,164,55,24,12]⟩,⟨[r0,r3,r4,r5,r9,r12,r13,r14,r18,r20,r21,r29,r36,r53,r66],[2,19,12,12,1,8,12,17,8,18,4,3,18,53,20]⟩,⟨[r0,r3,r4,r9,r12,r13,r21,r25,r28,r43,r78,r84],[30,172,324,45,42,304,240,79,45,324,20,149]⟩]
private theorem H2:FQ.allOkB 65536 19 C2=true:=by decide +kernel
private noncomputable abbrev C3:List FQ.C:=[⟨[r0,r3,r4,r11,r13,r18,r25,r28,r38,r43,r66,r78,r98],[46,428,922,182,384,1232,39,69,368,922,308,356,114]⟩,⟨[r0,r3,r4,r9,r13,r15,r16,r18,r30,r32,r39,r43,r59,r66,r79,r85],[4,56,24,1,24,24,16,148,12,4,36,56,32,37,12,2]⟩,⟨[r0,r3,r4,r9,r12,r13,r17,r18,r21,r28,r39,r43,r59,r63,r80,r98],[4,44,30,60,24,30,208,158,7,6,25,80,50,158,208,8]⟩,⟨[r0,r3,r4,r9,r13,r15,r16,r18,r32,r39,r43,r59,r66,r81,r85,r112],[4,56,24,1,24,24,16,148,4,36,56,32,37,24,2,12]⟩,⟨[r0,r10,r13,r21,r25,r30,r45,r48,r90,r98,r108,r126],[4,24,10,32,11,24,10,34,25,10,1,12]⟩,⟨[r0,r3,r6,r7,r10,r18,r21,r25,r29,r45,r49,r63,r90,r98],[10,57,72,72,20,20,20,19,15,23,72,20,79,30]⟩,⟨[r14,r50,r108],[1,1,1]⟩,⟨[r6,r7,r12,r13,r45,r91,r98],[1,1,1,1,3,1,4]⟩,⟨[r0,r4,r5,r13,r17,r21,r25,r45,r78,r98,r108,r112,r127],[2,170,170,26,12,16,14,22,170,90,128,7,13]⟩,⟨[r0,r3,r4,r6,r7,r13,r15,r20,r21,r28,r37,r44,r45,r59,r63,r98,r109],[2,22,13,2,2,15,91,26,16,3,26,260,176,13,104,320,79]⟩,⟨[r0,r3,r6,r7,r9,r12,r13,r16,r17,r20,r21,r28,r30,r37,r46,r59,r63],[2,26,13,13,30,12,13,81,4,27,16,1,4,27,112,27,108]⟩,⟨[r0,r3,r5,r6,r7,r10,r13,r18,r20,r21,r28,r37,r40,r59,r63,r66,r99],[8,88,27,60,60,320,60,316,25,64,12,25,16,52,384,8,112]⟩,⟨[r0,r3,r4,r8,r10,r13,r16,r17,r18,r20,r21,r30,r37,r38,r42,r63,r67,r99],[1,14,6,8,20,6,16,3,25,6,5,3,6,3,8,49,8,19]⟩,⟨[r0,r1,r10,r13,r15,r18,r21,r30,r39,r42,r51,r63,r66,r67,r79,r99],[1,8,1,6,6,41,1,3,7,8,14,37,1,8,3,1]⟩,⟨[r0,r3,r4,r8,r10,r13,r16,r18,r20,r21,r30,r37,r42,r52,r63,r67,r79,r99],[1,14,6,11,29,6,10,31,6,8,3,6,8,6,55,8,3,25]⟩,⟨[r0,r3,r4,r10,r12,r13,r20,r30,r32,r37,r39,r42,r53,r63,r66,r67,r79,r99],[2,28,12,2,12,12,12,6,15,12,31,28,82,40,2,28,6,2]⟩,⟨[r0,r3,r5,r6,r7,r9,r12,r13,r16,r17,r20,r21,r30,r37,r59,r63,r80,r99],[4,56,1,24,24,60,24,24,164,244,55,32,12,55,56,220,232,4]⟩,⟨[r0,r1,r13,r15,r17,r18,r21,r39,r42,r51,r63,r66,r67,r81,r99,r112],[1,8,6,6,1,41,1,7,8,14,37,1,8,5,1,2]⟩,⟨[r0,r3,r4,r8,r10,r13,r16,r17,r18,r20,r21,r37,r42,r52,r63,r67,r81,r99],[1,14,6,11,26,6,10,3,31,6,8,6,8,6,55,8,3,25]⟩,⟨[r0,r3,r4,r12,r13,r17,r20,r32,r37,r39,r42,r53,r63,r66,r67,r81,r99,r112],[2,28,12,12,12,2,12,15,12,31,28,82,40,2,28,10,2,4]⟩,⟨[r0,r3,r4,r6,r7,r8,r10,r13,r18,r20,r21,r28,r37,r42,r59,r63,r68,r99],[8,88,5,55,55,24,224,60,316,25,64,12,25,32,52,416,16,112]⟩,⟨[r0,r4,r9,r13,r16,r18,r20,r21,r22,r28,r37,r40,r51,r60,r63,r67,r122],[4,82,2,30,70,88,30,32,9,6,30,37,44,52,208,30,96]⟩,⟨[r0,r1,r4,r9,r13,r15,r18,r20,r21,r25,r30,r37,r42,r51,r60,r63,r67,r79],[8,85,33,2,52,40,268,23,64,4,24,23,62,104,10,360,62,24]⟩,⟨[r17,r73,r80],[1,1,1]⟩,⟨[r0,r4,r9,r13,r15,r18,r20,r29,r37,r42,r51,r63,r67,r69,r74,r80,r98,r112],[15,18,61,90,44,293,18,46,18,28,72,493,28,64,17,77,77,47]⟩,⟨[r0,r4,r11,r13,r16,r17,r18,r30,r38,r51,r60,r63,r67,r69,r99,r122],[3,80,52,18,80,9,43,9,61,42,80,117,26,37,5,52]⟩,⟨[r0,r1,r13,r15,r17,r18,r29,r30,r39,r42,r51,r63,r67,r69,r80,r116],[4,32,18,16,16,150,2,8,25,34,50,152,34,1,8,6]⟩,⟨[r0,r4,r9,r13,r15,r17,r18,r21,r30,r39,r51,r60,r63,r99,r117],[2,1,18,29,29,6,82,2,6,14,28,1,82,2,17]⟩,⟨[r0,r1,r4,r9,r13,r18,r20,r21,r22,r25,r37,r42,r51,r60,r63,r67,r81,r112],[8,85,33,2,52,268,23,64,40,4,23,142,104,10,360,62,48,24]⟩,⟨[r0,r4,r9,r13,r16,r17,r18,r20,r21,r22,r30,r37,r40,r51,r60,r63,r68,r122],[8,160,10,48,72,24,256,46,64,23,24,46,50,112,48,440,33,224]⟩,⟨[r0,r4,r6,r8,r13,r18,r20,r21,r25,r26,r29,r37,r42,r51,r60,r63,r68,r120,r122],[286,1347,868,21,2044,4020,215,572,328,217,429,215,648,2061,236,4880,448,434,496]⟩,⟨[r0,r3,r4,r5,r9,r11,r13,r20,r21,r28,r37,r40,r53,r60,r63,r66],[2,22,36,2,1,21,15,26,16,3,26,11,79,8,44,15]⟩]
private theorem H3:FQ.allOkB 524288 19 C3=true:=by decide +kernel
private noncomputable abbrev C4:List FQ.C:=[⟨[r0,r1,r3,r4,r9,r13,r15,r17,r20,r21,r30,r37,r42,r53,r60,r63,r67,r122],[12,94,168,170,15,72,76,36,165,96,36,165,97,492,5,660,99,4]⟩,⟨[r0,r3,r4,r6,r9,r13,r15,r20,r21,r26,r29,r37,r42,r53,r63,r68,r120,r122],[2,19,32,8,1,12,5,20,4,2,3,20,6,63,80,6,4,12]⟩,⟨[r0,r3,r7,r9,r11,r13,r16,r18,r22,r27,r28,r38,r63,r66,r69,r121,r122],[8,88,132,4,32,60,43,240,43,33,12,88,48,60,24,66,172]⟩,⟨[r0,r7,r11,r13,r16,r17,r22,r27,r30,r39,r40,r51,r63,r66,r69,r94,r121,r122],[16,76,52,96,637,48,57,19,48,440,100,224,16,152,312,80,38,228]⟩,⟨[r1,r4,r8,r42,r60,r67,r94],[1,1,1,1,1,1,4]⟩,⟨[r0,r1,r4,r8,r13,r16,r18,r28,r39,r42,r51,r60,r63,r68,r94,r122],[2,16,93,48,15,7,72,3,16,22,22,29,72,32,196,84]⟩,⟨[r73,r95],[1,1]⟩,⟨[r0,r2,r7,r11,r13,r16,r27,r28,r29,r39,r63,r69,r74,r95,r112,r114,r121],[4,46,52,1,57,34,13,33,12,17,66,33,156,34,78,19,26]⟩,⟨[r0,r4,r5,r9,r11,r13,r17,r18,r30,r39,r40,r51,r63,r69,r95,r122,r128],[8,38,38,76,64,48,24,328,24,75,50,112,312,11,416,38,38]⟩,⟨[r0,r1,r4,r7,r8,r10,r13,r17,r18,r20,r27,r30,r37,r39,r42,r51,r63,r67,r121,r128],[4,253,29,96,92,12,24,12,140,29,24,12,29,32,180,56,156,130,48,100]⟩,⟨[r0,r4,r8,r13,r18,r28,r30,r39,r42,r51,r63,r68,r69,r74,r112,r122,r128],[8,134,73,63,313,15,76,76,85,82,282,67,12,88,82,153,55]⟩,⟨[r0,r1,r7,r13,r15,r16,r18,r22,r27,r30,r39,r51,r63,r74,r112,r115,r121,r129],[4,40,4,24,6,75,88,17,1,76,32,56,156,52,64,38,2,68]⟩,⟨[r0,r3,r4,r7,r9,r13,r15,r20,r22,r27,r28,r37,r39,r53,r63,r66,r121,r122,r124],[8,88,8,28,4,60,44,72,1,7,12,72,64,309,48,60,14,4,64]⟩,⟨[r0,r3,r4,r6,r7,r9,r11,r13,r15,r20,r28,r37,r39,r53,r63,r98,r125],[2,22,19,10,10,46,14,15,26,18,3,18,16,79,72,60,1]⟩,⟨[r0,r3,r4,r9,r11,r13,r20,r22,r28,r37,r39,r40,r53,r63,r66,r106,r122],[6,66,54,3,17,45,54,11,9,54,48,33,224,36,45,13,44]⟩,⟨[r0,r2,r3,r4,r9,r13,r15,r17,r20,r28,r30,r37,r39,r42,r53,r63,r67,r125],[2,7,33,20,2,13,12,4,19,1,4,19,16,16,81,76,16,1]⟩,⟨[r0,r3,r4,r8,r11,r13,r20,r25,r28,r37,r39,r42,r53,r63,r68,r99,r122],[38,382,534,116,155,303,252,18,57,252,304,244,1231,1008,141,168,76]⟩,⟨[r4,r6,r7,r11,r53,r107,r125],[1,4,4,1,1,1,1]⟩,⟨[r0,r1,r4,r9,r11,r13,r18,r20,r21,r28,r37,r40,r48,r60,r63,r66],[8,1,57,4,84,60,316,25,64,12,25,44,88,32,176,60]⟩,⟨[r0,r3,r4,r5,r9,r13,r18,r20,r21,r28,r37,r40,r49,r60,r63,r66],[8,88,144,87,4,60,316,25,64,12,25,44,84,32,176,60]⟩,⟨[r0,r3,r4,r5,r9,r11,r13,r20,r21,r28,r37,r40,r50,r60,r63,r66],[2,22,36,2,1,21,15,26,16,3,26,11,79,8,44,15]⟩,⟨[r10,r63,r78,r88,r123],[1,1,1,1,1]⟩,⟨[r0,r3,r4,r9,r11,r13,r18,r20,r21,r25,r28,r37,r42,r63,r67,r89,r123],[78,758,267,14,505,635,2331,267,624,50,117,267,1068,3056,460,343,873]⟩,⟨[r0,r3,r4,r5,r9,r11,r13,r18,r28,r38,r42,r60,r63,r66,r69,r89],[8,88,150,131,4,90,60,316,12,69,19,19,48,60,5,38]⟩,⟨[r0,r1,r4,r9,r11,r13,r16,r18,r28,r39,r42,r48,r63,r68,r89,r123],[4,23,30,2,40,30,5,153,6,32,44,44,144,15,9,19]⟩,⟨[r0,r3,r4,r9,r13,r16,r18,r20,r28,r37,r39,r42,r49,r63,r66,r68,r123],[2,22,12,1,15,31,48,6,3,6,16,22,29,36,9,3,32]⟩,⟨[r0,r1,r3,r4,r9,r11,r13,r20,r28,r37,r39,r42,r50,r63,r66,r68,r123],[2,12,22,24,1,29,15,18,3,18,16,22,79,36,9,3,32]⟩,⟨[r0,r4,r5,r12,r13,r16,r17,r21,r22,r24,r28,r60,r63,r70,r78,r112],[2,47,3,2,26,68,52,16,24,7,14,44,96,48,14,22]⟩,⟨[r0,r3,r4,r9,r12,r13,r17,r21,r25,r29,r43,r98,r113],[2,15,17,8,1,17,8,12,5,1,17,10,4]⟩,⟨[r0,r3,r4,r5,r13,r14,r15,r16,r17,r18,r21,r33,r44,r45,r63,r65,r113],[4,56,24,24,24,97,25,72,152,92,32,32,8,38,92,32,12]⟩,⟨[r0,r3,r4,r5,r11,r13,r15,r17,r21,r23,r34,r44,r45,r65,r98,r113],[4,56,56,1,32,24,220,244,32,164,55,880,428,55,780,12]⟩,⟨[r0,r3,r4,r5,r13,r14,r15,r16,r17,r18,r21,r35,r44,r45,r63,r65,r113],[4,56,24,24,24,17,41,8,88,156,32,16,8,22,156,16,12]⟩]
private theorem H4:FQ.allOkB 262144 19 C4=true:=by decide +kernel
private noncomputable abbrev C5:List FQ.C:=[⟨[r0,r3,r4,r5,r9,r12,r13,r17,r18,r20,r21,r33,r46,r63,r78,r113],[4,56,196,196,63,25,24,24,164,57,32,57,392,392,172,12]⟩,⟨[r0,r4,r5,r9,r13,r15,r17,r18,r20,r21,r25,r29,r34,r51,r63,r98,r113],[24,12,7,92,200,20,96,60,5,144,56,12,5,188,80,112,48]⟩,⟨[r4,r5,r20,r34,r46,r52,r63,r78],[4,3,1,1,4,4,4,4]⟩,⟨[r0,r3,r4,r5,r9,r11,r13,r15,r20,r21,r29,r34,r46,r53,r63,r98],[2,19,22,2,35,10,12,19,20,4,3,20,4,61,80,44]⟩,⟨[r0,r3,r4,r5,r12,r13,r16,r17,r18,r20,r21,r24,r35,r46,r47,r63,r113],[2,28,41,41,12,12,28,12,54,14,16,29,14,110,12,110,6]⟩,⟨[r0,r3,r4,r5,r8,r10,r13,r14,r16,r17,r18,r21,r33,r63,r65,r99,r113],[1,14,6,6,3,23,6,18,18,38,23,8,8,23,8,25,3]⟩,⟨[r0,r3,r4,r5,r9,r11,r13,r16,r17,r18,r21,r34,r40,r63,r65,r99,r113],[12,168,168,59,76,96,72,268,508,224,96,109,56,224,109,76,36]⟩,⟨[r0,r1,r4,r9,r13,r15,r17,r18,r20,r21,r30,r34,r42,r51,r63,r67,r99,r113],[2,23,7,2,12,12,10,82,7,16,2,7,16,28,110,16,2,4]⟩,⟨[r0,r1,r4,r11,r13,r17,r18,r20,r21,r25,r28,r34,r42,r51,r63,r68,r99,r113],[2,9,11,6,16,8,36,3,16,3,1,3,8,20,48,4,2,4]⟩,⟨[r0,r3,r4,r5,r8,r11,r13,r16,r17,r21,r34,r52,r65,r99,r113],[4,56,56,1,12,32,24,164,244,32,55,56,55,100,12]⟩,⟨[r0,r1,r3,r4,r9,r11,r13,r15,r17,r20,r21,r30,r34,r42,r53,r63,r67,r113],[4,30,56,55,7,1,24,25,20,55,32,4,55,31,164,220,31,8]⟩,⟨[r0,r1,r3,r4,r9,r11,r13,r15,r17,r20,r21,r29,r34,r42,r53,r63,r68,r113],[2,13,25,39,3,14,12,4,8,25,12,1,25,14,75,100,7,4]⟩,⟨[r0,r3,r4,r5,r8,r10,r12,r13,r16,r17,r18,r21,r35,r63,r65,r99,r113],[1,14,6,6,6,27,6,6,14,34,27,8,7,27,7,29,3]⟩,⟨[r0,r4,r5,r9,r11,r13,r17,r18,r21,r25,r48,r66,r92,r113],[4,12,12,3,2,34,24,20,32,10,36,5,6,12]⟩,⟨[r0,r3,r4,r5,r12,r13,r17,r18,r21,r49,r66,r78,r92,r113],[4,56,289,289,25,24,24,252,32,57,63,32,88,12]⟩,⟨[r4,r5,r14,r50,r92],[2,2,1,1,1]⟩,⟨[r0,r3,r8,r12,r13,r17,r18,r20,r21,r33,r66,r78,r93,r113],[12,168,56,75,72,72,296,171,96,171,245,320,196,36]⟩,⟨[r0,r3,r4,r9,r11,r13,r17,r18,r20,r21,r25,r34,r40,r63,r66,r93,r113],[52,724,240,103,410,314,312,1860,240,416,2,240,320,1280,385,242,156]⟩,⟨[r0,r3,r9,r11,r13,r17,r18,r25,r38,r66,r78,r93,r113],[60,732,89,318,414,360,1276,54,480,319,16,374,180]⟩,⟨[r0,r1,r9,r13,r15,r17,r18,r29,r39,r42,r51,r63,r67,r69,r113],[4,26,6,24,22,16,150,2,25,28,50,152,28,1,8]⟩,⟨[r0,r1,r4,r9,r11,r13,r16,r17,r18,r25,r28,r39,r42,r51,r63,r68,r113],[10,20,30,6,21,83,115,40,20,18,5,80,30,94,20,15,20]⟩,⟨[r0,r3,r4,r8,r10,r11,r12,r13,r17,r20,r34,r39,r52,r66,r78,r93,r113],[12,168,403,214,192,171,75,72,72,403,403,96,1804,403,1144,492,36]⟩,⟨[r0,r3,r4,r9,r12,r13,r17,r20,r28,r34,r39,r42,r53,r63,r67,r69,r113],[2,26,13,3,12,13,8,13,1,13,28,27,81,76,27,12,4]⟩,⟨[r0,r3,r4,r11,r12,r13,r17,r20,r24,r28,r34,r39,r42,r53,r63,r68,r69,r113],[2,26,32,17,2,13,8,14,2,1,14,26,18,81,76,9,10,4]⟩,⟨[r0,r3,r9,r12,r13,r17,r18,r21,r22,r25,r42,r63,r66,r70,r93,r113],[68,856,347,70,456,1348,1840,544,470,48,470,1880,225,470,228,204]⟩,⟨[r0,r3,r9,r12,r13,r16,r17,r18,r20,r21,r25,r35,r66,r93,r113],[52,544,58,330,404,470,312,80,235,416,92,235,255,202,156]⟩]
private theorem H5:FQ.allOkB 262144 19 C5=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 63100500 in
theorem companionFrame53_6 {k l s a d o Z i b t R H T v g e m C W:ℤ}
  (a1:0 ≤ i)
  (d9:0≤b)
  (n:0 ≤ i-b)
  (f:0 ≤ -i+e)
  (J:0≤1-e)
  (b8:0≤H)
  (a4:0≤1-i-H)
  (a8:0 ≤ -2*d+o)
  (y:0≤1+2*d-o)
  (V:0≤g)
  (Q:0≤a)
  (G:0 ≤ -a-2*d+3*o+i)
  (c:0≤Z)
  (b9:0 ≤ m)
  (U:0≤2*o+4*g-m)
  (E:0≤k+2*i-m)
  (u:0≤t)
  (z:0≤k+3*i+T)
  (c0:0≤1+4*R-e+C)
  (F:0≤1+4*T+C)
  (p:0 ≤ -l+2*s-o)
  (b0:0≤2*a+2*i+4*R+m)
  (d4:0≤k+2*i)
  (e0:0≤1+2*d+i)
  (a3:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (e1:0 ≤ -k+2*a-4*H+2*W)
  (d3:0≤k-2*a+4*H-2*W)
  (L:0≤k-2*s+a+2*d-Z+6*i-2*b+4*t+2*v)
  (a5:0≤7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*t+2*v)
  (N:0≤1+t+v-g)
  (a7:0 ≤ -s∨0≤l-2*s+o)
  (a0:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (q:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (D:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (x:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (w:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (S:0 ≤ -b∨0 ≤ -1+a∨0 ≤ -1+k+2*i-m)
  (h:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (c3:0 ≤ -b∨0 ≤ -a∨0 ≤ -2+a∨0≤1+k∨0≤R)
  (P:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (j:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (r:0 ≤ -s∨0 ≤ -4*s-4*t+C∨0 ≤ -4*s+2*d-o-4*T)
  (B:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (b2:0≤l+o+2*T+2*g∨0 ≤ -2*t-2*R+2*T+2*g)
  (b4:0≤k-2*a-4*R+4*H∨0≤k+l-o+4*H-2*g)
  (b5:0 ≤ -g∨0 ≤ -t)
  (c8:0 ≤ -2-v∨0≤v)
  (K:0 ≤ -s∨0 ≤ -1+s)
  (A:0 ≤ -1+t-g∨0 ≤ -1-t+g∨0≤t+v-g)
  (O:0 ≤ -1-d∨0≤d)
  (b3:0 ≤ -o∨0 ≤ -1+o)
  (b6:0 ≤ -s+d∨0 ≤ -1+s-d)
  (a9:0 ≤ -R+T∨0 ≤ -4+R-T)
  (a2:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (c1:0 ≤ -2-k∨0≤k)
  (c7:0 ≤ -g∨0 ≤ -1+g)
  (c2:0 ≤ -k∨0 ≤ -2+k)
  (M:0 ≤ -d∨0 ≤ -1+d)
  (a6:0 ≤ -i∨0 ≤ -1+i)
  (c5:0 ≤ -m∨0 ≤ -1+m)
  (c6:0 ≤ -b∨0 ≤ -1+b)
  (d5:0 ≤ -2+k-2*i∨0 ≤ -k+2*i)
  (c9:0 ≤ -k-2*i∨0 ≤ -2+k+2*i)
  (d6:0 ≤ -2-k-2*T∨0≤k+2*T)
  (I:0 ≤ -v∨0 ≤ -2+v)
  (d7:0 ≤ -2*d∨0 ≤ -2+2*d)
  (b7:0 ≤ -a+2*o+Z∨0 ≤ -2+a-2*o-Z)
  (d0:0 ≤ -2*s+a-Z∨0 ≤ -2+2*s-a+Z)
  (c4:0 ≤ -W∨0 ≤ -1+W)
  (b1:0 ≤ -1-R∨0≤R)
  (d1:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (d8:0 ≤ -2+2*a-v∨0 ≤ -2*a+v)
  (d2:0 ≤ -4+R-T-4*g∨0 ≤ -R+T+4*g) :
    0≤41*k-8*l-39*s+8*a+19*d-5*o+6*Z+137*i-14*b+6*t+3*v:=by
 by_contra hneg
 have hc:41*k-8*l-39*s+8*a+19*d-5*o+6*Z+137*i-14*b+6*t+3*v ≤ -1:=Int.le_sub_one_of_lt (Int.not_le.mp hneg)
 let env:List ℤ:=[k,l,s,a,d,o,Z,i,b,t,R,H,T,v,g,e,m,C,W]
 have hc:FQ.rden env r0:=hc
 have a1:FQ.rden env r1:=a1
 have d9:FQ.rden env r2:=d9
 have n:FQ.rden env r3:=n
 have f:FQ.rden env r4:=f
 have J:FQ.rden env r5:=J
 have b8:FQ.rden env r6:=b8
 have a4:FQ.rden env r7:=a4
 have a8:FQ.rden env r8:=a8
 have y:FQ.rden env r9:=y
 have V:FQ.rden env r10:=V
 have Q:FQ.rden env r11:=Q
 have G:FQ.rden env r12:=G
 have c:FQ.rden env r13:=c
 have b9:FQ.rden env r14:=b9
 have U:FQ.rden env r15:=U
 have E:FQ.rden env r16:=E
 have u:FQ.rden env r17:=u
 have z:FQ.rden env r18:=z
 have c0:FQ.rden env r19:=c0
 have F:FQ.rden env r20:=F
 have p:FQ.rden env r21:=p
 have b0:FQ.rden env r22:=b0
 have d4:FQ.rden env r23:=d4
 have e0:FQ.rden env r24:=e0
 have a3:FQ.rden env r25:=a3
 have e1:FQ.rden env r26:=e1
 have d3:FQ.rden env r27:=d3
 have L:FQ.rden env r28:=L
 have a5:FQ.rden env r29:=a5
 have N:FQ.rden env r30:=N
 have a7:FQ.rden env r31 ∨ FQ.rden env r32:=a7
 have a0:FQ.rden env r33 ∨ FQ.rden env r34 ∨ FQ.rden env r35:=a0
 have q:FQ.rden env r36 ∨ FQ.rden env r37:=q
 have D:FQ.rden env r38 ∨ FQ.rden env r39:=D
 have x:FQ.rden env r40 ∨ FQ.rden env r41 ∧ FQ.rden env r42:=x
 have w:FQ.rden env r43 ∨ FQ.rden env r44 ∧ FQ.rden env r45 ∨ FQ.rden env r46 ∧ FQ.rden env r47:=w
 have S:FQ.rden env r48 ∨ FQ.rden env r49 ∨ FQ.rden env r50:=S
 have h:FQ.rden env r51 ∨ FQ.rden env r52 ∨ FQ.rden env r53:=h
 have c3:FQ.rden env r54 ∨ FQ.rden env r55 ∨ FQ.rden env r56 ∨ FQ.rden env r57 ∨ FQ.rden env r58:=c3
 have P:FQ.rden env r59 ∨ FQ.rden env r60:=P
 have j:FQ.rden env r61 ∨ FQ.rden env r62 ∨ FQ.rden env r63:=j
 have r:FQ.rden env r64 ∨ FQ.rden env r65 ∨ FQ.rden env r66:=r
 have B:FQ.rden env r67 ∨ FQ.rden env r68:=B
 have b2:FQ.rden env r69 ∨ FQ.rden env r70:=b2
 have b4:FQ.rden env r71 ∨ FQ.rden env r72:=b4
 have b5:FQ.rden env r73 ∨ FQ.rden env r74:=b5
 have c8:FQ.rden env r75 ∨ FQ.rden env r76:=c8
 have K:FQ.rden env r77 ∨ FQ.rden env r78:=K
 have A:FQ.rden env r79 ∨ FQ.rden env r80 ∨ FQ.rden env r81:=A
 have O:FQ.rden env r82 ∨ FQ.rden env r83:=O
 have b3:FQ.rden env r84 ∨ FQ.rden env r85:=b3
 have b6:FQ.rden env r86 ∨ FQ.rden env r87:=b6
 have a9:FQ.rden env r88 ∨ FQ.rden env r89:=a9
 have a2:FQ.rden env r90 ∨ FQ.rden env r91:=a2
 have c1:FQ.rden env r92 ∨ FQ.rden env r93:=c1
 have c7:FQ.rden env r94 ∨ FQ.rden env r95:=c7
 have c2:FQ.rden env r96 ∨ FQ.rden env r97:=c2
 have M:FQ.rden env r98 ∨ FQ.rden env r99:=M
 have a6:FQ.rden env r100 ∨ FQ.rden env r101:=a6
 have c5:FQ.rden env r102 ∨ FQ.rden env r103:=c5
 have c6:FQ.rden env r104 ∨ FQ.rden env r105:=c6
 have d5:FQ.rden env r106 ∨ FQ.rden env r107:=d5
 have c9:FQ.rden env r108 ∨ FQ.rden env r109:=c9
 have d6:FQ.rden env r110 ∨ FQ.rden env r111:=d6
 have I:FQ.rden env r112 ∨ FQ.rden env r113:=I
 have d7:FQ.rden env r114 ∨ FQ.rden env r115:=d7
 have b7:FQ.rden env r116 ∨ FQ.rden env r117:=b7
 have d0:FQ.rden env r118 ∨ FQ.rden env r119:=d0
 have c4:FQ.rden env r120 ∨ FQ.rden env r121:=c4
 have b1:FQ.rden env r122 ∨ FQ.rden env r123:=b1
 have d1:FQ.rden env r124 ∨ FQ.rden env r125:=d1
 have d8:FQ.rden env r126 ∨ FQ.rden env r127:=d8
 have d2:FQ.rden env r128 ∨ FQ.rden env r129:=d2
 let _k0:=FQ.applyCB env 65536 19 C0 H0
 let _k1:=FQ.applyCB env 131072 19 C1 H1
 let _k2:=FQ.applyCB env 65536 19 C2 H2
 let _k3:=FQ.applyCB env 524288 19 C3 H3
 let _k4:=FQ.applyCB env 262144 19 C4 H4
 let _k5:=FQ.applyCB env 262144 19 C5 H5
 rcases K with K|K
 ·rcases O with O|O
  ·exact _k0 0 rfl hc n Q G c b9 E p e0 a5 K O
  ·exact _k0 1 rfl hc a1 n Q G c b9 E p a5 K O
 ·rcases j with j|j|j
  ·exact _k0 2 rfl j K
  ·rcases r with r|r|r
   ·exact _k0 3 rfl r K
   ·rcases q with q|q
    ·{rcases O with O|O;{exact _k0 4 rfl hc n f J y G c E u p b0 a5 j K O};{rcases A with A|A|A;{exact _k0 5 rfl hc n f y V G c E c0 p d4 N q j r A O};{rcases D with D|D;{rcases a7 with a7|a7;{exact _k0 6 rfl a7 K};{rcases c5 with c5|c5;{rcases w with w|w|w;{rcases b6 with b6|b6;{exact _k0 7 rfl hc a1 n c u p d4 N q D r K A b6 c5};{exact _k0 8 rfl f y a7 D w b6}};{exact _k0 9 rfl u w.1 A};{rcases a6 with a6|a6;{rcases b6 with b6|b6;{exact _k0 10 rfl hc a1 n c u p d4 N q w.1 w.2 r K b6 c5};{exact _k0 11 rfl y a7 D b6 a6}};{rcases c6 with c6|c6;{exact _k0 12 rfl hc f y c b9 E u c0 N a7 q D j A O a6 c6};{rcases c3 with c3|c3|c3|c3|c3;{exact _k0 13 rfl c3 c6};{exact _k0 14 rfl f J u b0 c3 j K c5};{rcases b4 with b4|b4;{exact _k0 15 rfl hc n f a4 c u c0 p N q w.1 w.2 c3 r b4 O a6 c5};{exact _k0 16 rfl hc n f a4 G c u c0 a5 q D w.1 w.2 j b4 O a6 c5}};{exact _k0 17 rfl hc n f y c u c0 N a7 q D c3 j A O a6 c5};{exact _k0 18 rfl u c3 j K}}}}};{exact _k0 19 rfl hc n f y c E u c0 N a7 q D j r A O c5}}};{exact _k0 20 rfl hc n f J G c E u a3 L N q D r A O}};{rcases c2 with c2|c2;{rcases a6 with a6|a6;{rcases b6 with b6|b6;{exact _k0 21 rfl hc a1 n a8 V c E u p d4 q r K A b6};{exact _k0 22 rfl y G E u q r b6 c2 a6}};{rcases a2 with a2|a2;{exact _k0 23 rfl hc n f b9 E u c0 p b0 a3 a5 q j O a2 a6};{rcases b3 with b3|b3;{exact _k0 24 rfl f J G c O b3 a2};{rcases w with w|w|w;{exact _k0 25 rfl f w a6};{rcases b4 with b4|b4;{exact _k0 26 rfl hc n f a4 V G c E u c0 p q w.2 j b4 A b3 a6};{exact _k0 27 rfl hc n f a4 V G c E u c0 p q w.2 j b4 A b3 a6}};{rcases b4 with b4|b4;{rcases h with h|h|h;{exact _k0 28 rfl hc f a4 y G c E u c0 p q w.1 h r b4 A O a6};{exact _k0 29 rfl hc n f a4 c u c0 p q w.1 w.2 h r b4 A O a2 a6};{exact _k0 30 rfl hc n f a4 y G c u c0 p q w.1 h r b4 A O a6}};{exact _k0 31 rfl hc n a4 y G c E u p q w.1 r b4 A O a6}}}}}};{exact _k1 0 rfl hc a1 n y V G c E u p q r A O c2}}}}
    ·{rcases c8 with c8|c8;{exact _k1 1 rfl hc n f y V c U E c0 b0 L a5 N q j r c8};{rcases d0 with d0|d0;{rcases O with O|O;{exact _k1 2 rfl hc n f y G c E u p q r c8 K O d0};{exact _k1 3 rfl hc a1 n f G c E u p q r c8 K O d0}};{rcases O with O|O;{exact _k1 4 rfl hc n f J y G E u p b0 a5 j K O d0};{exact _k1 5 rfl hc n f y G c E u p b0 q j r c8 O d0}}}}
   ·rcases c6 with c6|c6
    ·exact _k1 6 rfl hc f J y G c E u z p b0 a5 j r K c6
    ·{rcases b3 with b3|b3;{rcases a2 with a2|a2;{exact _k1 7 rfl hc n f J y E u z p b0 a3 L j r K a2};{rcases D with D|D;{exact _k1 8 rfl hc n f J G c z L D r K b3 a2};{rcases w with w|w|w;{exact _k1 9 rfl n f w c6};{exact _k1 10 rfl f J G c w.2 b3 a2};{exact _k1 11 rfl hc n f J y G c E u z b0 N D w.1 j r a2}}}};{exact _k1 12 rfl hc n f J y G c U E u z p b0 N j r b3}}
  ·rcases I with I|I
   ·rcases r with r|r|r
    ·exact _k0 3 rfl r K
    ·{rcases q with q|q;{rcases O with O|O;{exact _k1 13 rfl hc n f J y G c U E F p a5 q j K O};{rcases h with h|h|h;{exact _k1 14 rfl hc a1 V G c E u z p L q h j r K O};{rcases w with w|w|w;{exact _k1 15 rfl hc n f V G c u z p L q w h j r K O};{rcases a2 with a2|a2;{exact _k1 16 rfl hc n f J a8 b9 E u a5 q r K O a2 I};{exact _k1 17 rfl hc n f J V G c u z p L q w.2 h j r a2}};{exact _k1 18 rfl hc n f J c u z p L q w.1 w.2 h j r K O}};{exact _k1 19 rfl hc n f J V G c b9 u z p N q h j r O}}};{rcases a7 with a7|a7;{exact _k0 6 rfl a7 K};{rcases P with P|P;{rcases w with w|w|w;{rcases c2 with c2|c2;{exact _k1 20 rfl f E u q w r K c2};{rcases A with A|A|A;{exact _k1 21 rfl hc n f y V c U E p L N q w P r A};{exact _k1 22 rfl hc n f y G c u z F p L N q w P j A};{rcases O with O|O;{exact _k1 23 rfl hc a1 d9 y G c p L q w P r O c2 I};{rcases a9 with a9|a9;{rcases b7 with b7|b7;{exact _k1 24 rfl hc a1 n f V c E u p b0 q j r A O a9 c2 b7};{exact _k1 25 rfl f y G c w b7}};{rcases x with x|x;{exact _k1 26 rfl hc a1 n f y c E u p q x P r A c2 I};{rcases B with B|B;{exact _k1 27 rfl hc a1 n f y c U E u z p q x.2 r B A a9 I};{exact _k1 28 rfl hc n f y c E u z p q x.2 w P r B A a9 I}}}}}}};{rcases A with A|A|A;{exact _k1 29 rfl hc n f b8 a4 V c U E p a5 N q w.2 P r A};{exact _k0 9 rfl u w.1 A};{exact _k1 30 rfl hc n f b8 a4 c U E u p q w.1 w.2 P r K A}};{exact _k1 31 rfl hc n J b8 a4 y G c u z F p L N q w.1 P j}};{rcases a9 with a9|a9;{exact _k2 0 rfl hc a1 n f y V c U E p b0 L P j K a9};{rcases d6 with d6|d6;{rcases x with x|x;{rcases w with w|w|w;{exact _k2 1 rfl hc d9 f y V c E z p L q x w j r d6 I};{exact _k2 2 rfl hc n f J Q c E u p L q x w.1 w.2 P r};{exact _k2 3 rfl hc n f J y Q c z F p L q x w.1 P j}};{rcases D with D|D;{exact _k2 4 rfl hc n f J y Q c E u z p L q D x.2 j r a9};{rcases B with B|B;{rcases h with h|h|h;{rcases b7 with b7|b7;{exact _k2 5 rfl hc a1 G c u z p N D x.2 h j B a9 I b7};{exact _k2 6 rfl hc y G c u z p N D x.2 h j B a9 I b7}};{exact _k2 7 rfl f Q h P};{exact _k2 8 rfl hc n f y c U u F N a7 q D x.2 h j B a9 I}};{rcases h with h|h|h;{rcases b5 with b5|b5;{exact _k2 9 rfl hc a1 f a8 Q c E u z L q D x.2 h r B b5 a9};{exact _k2 10 rfl hc f a8 Q c E z L a5 a7 D x.2 h B b5 a9 I}};{exact _k2 7 rfl f Q h P};{exact _k2 11 rfl hc n f J y Q c U L a7 q D x.2 h r B I}}}}};{exact _k2 12 rfl hc a1 n f y V Q c U p L q j r K d6 I}}}}}}
    ·{rcases q with q|q;{rcases h with h|h|h;{rcases A with A|A|A;{exact _k2 13 rfl hc V c U E z F p a3 N q h j r K A};{exact _k2 14 rfl hc f J y G c E u z F a5 q h j K A I};{exact _k2 15 rfl hc a8 c U E z F p a3 q h j r K A I}};{rcases A with A|A|A;{rcases S with S|S|S;{exact _k2 16 rfl hc f J V c U z F p a3 N q S h r K A};{rcases w with w|w|w;{exact _k2 17 rfl hc n f V G c z F p N q w h j r K A};{rcases M with M|M;{rcases a2 with a2|a2;{exact _k2 18 rfl hc n f J p a3 a5 w.2 S K a2 M};{exact _k2 19 rfl f J G c w.2 a2 M}};{exact _k2 20 rfl hc n f J a8 V c z F p N q S h j A M}};{exact _k2 21 rfl hc n f J y G c z F p N q w.1 h j K A}};{exact _k2 22 rfl hc n f J y V G c b9 U F p N q S r A}};{exact _k2 23 rfl hc n f J y G c u z F p L q h j K A};{rcases S with S|S|S;{exact _k2 24 rfl hc a8 Q c U z F p a3 q S h r K A I};{rcases a6 with a6|a6;{exact _k2 25 rfl hc n a8 V G c z F p q h r K A a6 I};{rcases w with w|w|w;{exact _k0 25 rfl f w a6};{rcases a2 with a2|a2;{exact _k2 26 rfl hc n f J V z F p a3 q w.2 S h j A a2 I};{exact _k2 27 rfl hc n f J V G c z F p q w.2 h j A a2 I}};{exact _k2 28 rfl hc n f J y G c z F p q w.1 h j K A I}}};{exact _k2 29 rfl hc n f J y V G c b9 U F p q S r A I}}};{exact _k2 30 rfl hc n f J y G c b9 z F p a5 q h r}};{rcases P with P|P;{rcases a7 with a7|a7;{exact _k0 6 rfl a7 K};{rcases M with M|M;{rcases w with w|w|w;{rcases b3 with b3|b3;{exact _k2 31 rfl hc n f y G c p a3 L w K b3};{rcases D with D|D;{exact _k3 0 rfl hc n f Q c z a3 L D w r K M};{rcases A with A|A|A;{exact _k3 1 rfl hc n f y c U E z N a7 D w P r A b3};{exact _k3 2 rfl hc n f y G c u z p L D w P j A M};{exact _k3 3 rfl hc n f y c U E z a7 D w P r A b3 I}}}};{rcases c9 with c9|c9;{rcases d8 with d8|d8;{rcases a2 with a2|a2;{rcases S with S|S|S;{exact _k3 4 rfl hc V c p a3 N w.2 S a2 M c9 d8};{exact _k3 5 rfl hc n b8 a4 V z p a3 a5 w.2 S j a2 M};{exact _k3 6 rfl b9 S c9}};{exact _k3 7 rfl b8 a4 G c w.2 a2 M}};{exact _k3 8 rfl hc f J c u p a3 w.2 K M c9 I d8}};{exact _k3 9 rfl hc n f b8 a4 c U F p L q w.1 w.2 P j M c9}};{exact _k3 10 rfl hc n b8 a4 y G c E u F p L N q w.1 P j}};{rcases x with x|x;{exact _k3 11 rfl hc n J b8 a4 V c z F p L q x P j r M};{rcases B with B|B;{rcases D with D|D;{exact _k3 12 rfl hc n f a8 V c E u z F p N q D x.2 j B M};{rcases A with A|A|A;{rcases h with h|h|h;{exact _k3 13 rfl hc a1 V c U z p N D x.2 h j r B A M};{exact _k3 14 rfl hc n f a8 V c E z F p N q x.2 h j B A M};{exact _k3 15 rfl hc n f V G c F N a7 q D x.2 h j r B A M}};{exact _k3 16 rfl hc n J b8 a4 y G c E u F p N q P j A M};{rcases h with h|h|h;{exact _k3 17 rfl hc a1 c U u z p D x.2 h j r B A M I};{exact _k3 18 rfl hc n f a8 V c E u z F p q x.2 h j B A M};{exact _k3 19 rfl hc n f G c u F a7 q D x.2 h j r B A M I}}}};{exact _k3 20 rfl hc n f b8 a4 a8 V c z F p L q x.2 P j B M}}}}};{rcases b2 with b2|b2;{rcases b1 with b1|b1;{rcases c4 with c4|c4;{rcases h with h|h|h;{rcases B with B|B;{rcases x with x|x;{exact _k3 21 rfl hc f y c E z F p b0 L q x h P j B b1};{rcases A with A|A|A;{exact _k3 22 rfl hc a1 f y c U z F p a3 N q x.2 h P j B A};{rcases b5 with b5|b5;{exact _k3 23 rfl u b5 A};{rcases M with M|M;{exact _k3 24 rfl hc f y c U z F a5 q x.2 h j B b2 b5 A M I};{rcases D with D|D;{exact _k3 25 rfl hc f Q c E u z N D h P j B b2 M b1};{rcases b7 with b7|b7;{exact _k3 26 rfl hc a1 c U u z a5 N D x.2 h j B b2 A b7};{exact _k3 27 rfl hc f y c U u z p N D h P j M b7}}}}};{exact _k3 28 rfl hc a1 f y c z F p b0 a3 q x.2 h P j B A I}}};{rcases x with x|x;{exact _k3 29 rfl hc f y c E u z F p b0 N q x h P j B b1};{exact _k3 30 rfl hc f b8 a8 c z F p a3 e1 a5 q x.2 h P j B c4 b1}}};{exact _k2 7 rfl f Q h P};{rcases x with x|x;{exact _k3 31 rfl hc n f J y Q c F p L q x h P j r};{rcases B with B|B;{exact _k4 0 rfl hc a1 n f y c U u F p N q x.2 h P j B b1};{exact _k4 1 rfl hc n f b8 y c U F p e1 a5 q x.2 h j B c4 b1}}}};{rcases D with D|D;{exact _k4 2 rfl hc n a4 y Q c E z b0 d3 L D j r b2 c4 b1};{rcases h with h|h|h;{rcases c7 with c7|c7;{rcases x with x|x;{exact _k4 3 rfl hc a4 Q c E u b0 d3 N D x h j r b2 c7 c4 b1};{rcases B with B|B;{exact _k4 4 rfl a1 f a8 x.2 P B c7};{exact _k4 5 rfl hc a1 f a8 c E z L D x.2 h P j B c7 b1}}};{rcases b5 with b5|b5;{exact _k4 6 rfl b5 c7};{rcases d7 with d7|d7;{exact _k4 7 rfl hc d9 a4 Q c E d3 L a5 D j b2 b5 c7 I d7 c4};{rcases d2 with d2|d2;{rcases x with x|x;{exact _k4 8 rfl hc f J y Q c u z N D x h j b2 c7 b1 d2};{rcases B with B|B;{exact _k4 9 rfl hc a1 f a4 a8 V c u z F d3 N q D x.2 h j B c4 d2};{exact _k4 10 rfl hc f a8 c z L N D x.2 h j B b2 b5 I b1 d2}}};{exact _k4 11 rfl hc a1 a4 c U E z b0 d3 N D h j b5 I d7 c4 d2}}}}};{exact _k2 7 rfl f Q h P};{rcases d1 with d1|d1;{exact _k4 12 rfl hc n f a4 y c U F b0 d3 L q D h j r c4 b1 d1};{rcases M with M|M;{exact _k4 13 rfl hc n f b8 a4 y Q c U F L q D h j M d1};{rcases d5 with d5|d5;{rcases x with x|x;{exact _k4 14 rfl hc n f y Q c F b0 L q D x h j r d5 b1};{rcases B with B|B;{exact _k4 15 rfl hc d9 n f y c U u F L N q D x.2 h j B d1};{exact _k4 16 rfl hc n f a8 Q c F a3 L q D x.2 h j B M b1}}};{exact _k4 17 rfl f b8 a4 Q h d5 d1}}}}}}};{rcases x with x|x;{rcases S with S|S|S;{exact _k4 18 rfl hc a1 f y Q c z F p L q x S P j r};{exact _k4 19 rfl hc n f J y c z F p L q x S P j r};{exact _k4 20 rfl hc n f J y Q c F p L q x S P j r}};{rcases a9 with a9|a9;{exact _k4 21 rfl V j K a9 b1};{rcases B with B|B;{exact _k4 22 rfl hc n f y Q c z F p a3 L q x.2 j B a9 b1};{rcases D with D|D;{exact _k4 23 rfl hc n f J y Q c z L D x.2 P j r b2 a9};{rcases S with S|S|S;{exact _k4 24 rfl hc a1 f y Q c E z L D x.2 S j B a9 b1};{exact _k4 25 rfl hc n f y c E z F L q D x.2 S j r B b1};{exact _k4 26 rfl hc a1 n f y Q c F L q D x.2 S j r B b1}}}}}}};{exact _k4 27 rfl hc f J G c E u p b0 e0 L P j b2 K I}}}}
   ·rcases r with r|r|r
    ·exact _k0 3 rfl r K
    ·{rcases M with M|M;{rcases w with w|w|w;{exact _k4 28 rfl hc n f y G c u p a3 a5 w M I};{rcases a0 with a0|a0|a0;{exact _k4 29 rfl hc n f J c b9 U E u z p a0 w.1 w.2 j r I};{exact _k4 30 rfl hc n f J Q c U u p d4 a0 w.1 w.2 r M I};{exact _k4 31 rfl hc n f J c b9 U E u z p a0 w.1 w.2 j r I}};{rcases a0 with a0|a0|a0;{exact _k5 0 rfl hc n f J y G c u z F p a0 w.1 j K I};{rcases h with h|h|h;{exact _k5 1 rfl hc f J y c U u z F p a3 a5 a0 h j M I};{exact _k5 2 rfl f J F a0 w.1 h j K};{exact _k5 3 rfl hc n f J y Q c U F p a5 a0 w.1 h j M}};{exact _k5 4 rfl hc n f J G c E u z F p e0 a0 w.1 w.2 j I}}};{rcases a0 with a0|a0|a0;{exact _k5 5 rfl hc n f J a8 V c b9 E u z p a0 j r M I};{rcases x with x|x;{exact _k5 6 rfl hc n f J y Q c E u z p a0 x j r M I};{rcases h with h|h|h;{rcases B with B|B;{exact _k5 7 rfl hc a1 f y c U u z F p N a0 x.2 h j B M I};{exact _k5 8 rfl hc a1 f Q c u z F p a3 L a0 x.2 h j B M I}};{exact _k5 9 rfl hc n f J a8 Q c E u p a0 h r M I};{rcases B with B|B;{exact _k5 10 rfl hc a1 n f y Q c U u F p N a0 x.2 h j B I};{exact _k5 11 rfl hc a1 n f y Q c U u F p a5 a0 x.2 h j B I}}}};{exact _k5 12 rfl hc n f J a8 V G c E u z p a0 j r M I}}}
    ·{rcases c1 with c1|c1;{rcases S with S|S|S;{exact _k5 13 rfl hc f J y Q c u z p a3 S r c1 I};{exact _k5 14 rfl hc n f J G c u z p S r K c1 I};{exact _k5 15 rfl f J b9 S c1}};{rcases a0 with a0|a0|a0;{exact _k5 16 rfl hc n a8 G c u z F p a0 r K c1 I};{rcases x with x|x;{exact _k5 17 rfl hc n f y Q c u z F p a3 a0 x j r c1 I};{rcases b2 with b2|b2;{rcases D with D|D;{exact _k5 18 rfl hc n y Q c u z a3 D r K c1 I};{rcases h with h|h|h;{rcases B with B|B;{exact _k5 19 rfl hc a1 y c U u z a5 D x.2 h j B b2 I};{exact _k5 20 rfl hc a1 f y Q c E u z a3 L D x.2 h j B I}};{exact _k5 21 rfl hc n f a8 V Q G c u F a0 D h r K c1 I};{rcases B with B|B;{exact _k5 22 rfl hc n f y G c u F L a0 D x.2 h j B b2 I};{exact _k5 23 rfl hc n f Q G c u F e0 L a0 D x.2 h j B b2 I}}}};{exact _k5 24 rfl hc n y G c u z p b0 a3 x.2 j r b2 c1 I}}};{exact _k5 25 rfl hc n y G c E u z F p a3 a0 r c1 I}}}
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
