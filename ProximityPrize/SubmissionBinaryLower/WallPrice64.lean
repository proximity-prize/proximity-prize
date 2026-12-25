import ProximityPrize.SubmissionBinaryLower.WallZero67
import ProximityPrize.SubmissionBinaryLower.WallFar67
import ProximityPrize.SubmissionBinaryLower.WallNear67
import ProximityPrize.SubmissionBinaryLower.WallLaw67
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.v 0) (.k 11)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def fr2:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 3))
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul 2 (.v 2))) (.v 6)) (.v 0))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 0)) (.v 1)) (.mul 4 (.v 4))) (.v 5))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 16))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 1))
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 0)) (.k 1))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.mul 44 (.v 0)) (.mul 289 (.v 1))) (.mul (-179) (.v 2))) (.mul (-198) (.v 3))) (.mul 256 (.v 4))) (.mul (-403) (.v 5))) (.mul 120 (.v 6))) (.mul 33 (.v 7))))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 2 (.v 0)) (.v 8)) (.mul 4 (.v 5))) (.mul 3 (.v 4)))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.add (.v 7) (.v 9))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.sub (.v 3) (.mul 2 (.v 9)))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.sub (.sub (.mul 30 (.v 6)) (.mul 15 (.v 3))) (.mul 12 (.v 9)))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 8) (.mul 2 (.v 3))) (.v 10)) (.v 1))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 1)) (.v 4)) (.mul 4 (.v 5))) (.v 8))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 3)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 5 (.v 4))) (.k 2)) (.mul 5 (.v 8)))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 5))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def fr20:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 16))
private noncomputable def fr21:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 8))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 2 (.v 0)) (.v 9)) (.mul 4 (.v 5))) (.mul 3 (.v 4)))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.add (.v 7) (.v 8))
private noncomputable def fr24:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.v 1)) (.k 1))
private noncomputable def fr25:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 9) (.mul 2 (.v 3))) (.v 10)) (.v 1))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.sub (.v 3) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 9))))
private noncomputable def fr27:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr28:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 16))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 3) (.v 0)) (.v 1)) (.v 9))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr31:FQ.R:=.lt (.v 8) (.k 21)
private noncomputable def fr32:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 9))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.sub (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 8))) (.mul 5 (.v 3)))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 4))
private noncomputable def fr35:FQ.R:=.le (.k 21) (.v 0)
private noncomputable def fr36:FQ.R:=.lt (.v 1) (.k 6)
private noncomputable def fr37:FQ.R:=.lt (.v 2) (.k 1)
private noncomputable def fr38:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 3) (.v 4)) (.mul 2 (.v 1))))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.sub (.k 16) (.v 5))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 2 (.v 6)) (.v 0)) (.mul 4 (.v 7))) (.mul 3 (.v 2)))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 8))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 8)) (.mul 4 (.add (.sub (.v 6) (.v 3)) (.v 0))))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def fr44:FQ.R:=.le (.k 11) (.v 0)
private noncomputable def fr45:FQ.R:=.lt (.v 1) (.k 10)
private noncomputable def fr46:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 4))
private noncomputable def fr47:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 2 (.v 1)) (.v 5)) (.mul 4 (.v 6))) (.mul 3 (.v 2)))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.sub (.mul 4 (.add (.sub (.v 1) (.v 0)) (.v 5))) (.mul 5 (.v 3)))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 16))
private noncomputable def fr50:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr51:FQ.R:=.le (.k 10) (.v 0)
private noncomputable def fr52:FQ.R:=.le (.k 0) (.sub (.k 16) (.v 8))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 3))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 3)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 9))))
private noncomputable def fr55:FQ.R:=.le (.k 21) (.v 8)
private noncomputable def fr56:FQ.R:=.le (.k 6) (.v 9)
private noncomputable def fr57:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 9)))
private noncomputable def fr58:FQ.R:=.le (.k 0) (.sub (.k 16) (.v 10))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.add (.v 7) (.v 10))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 3))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 3)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 8))))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 2) (.v 3)) (.mul 2 (.v 0))))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 32))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 4))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 2 (.v 6)) (.v 7)) (.mul 4 (.v 8))) (.mul 3 (.v 1)))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr67:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 7) (.mul 2 (.v 5))) (.v 9)) (.v 2))
private noncomputable def fr68:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 5)) (.mul 4 (.add (.sub (.v 6) (.v 2)) (.v 7))))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr71:FQ.R:=.lt (.v 0) (.k 23)
private noncomputable def fr72:FQ.R:=.le (.k 11) (.v 1)
private noncomputable def fr73:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 2)) (.mul 2 (.v 1)))
private noncomputable def fr74:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 32))
private noncomputable def fr75:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 3))
private noncomputable def fr76:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 2 (.v 5)) (.v 6)) (.mul 4 (.v 7))) (.mul 3 (.v 8)))
private noncomputable def fr77:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 8))
private noncomputable def fr78:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 6) (.mul 2 (.v 4))) (.v 9)) (.v 0))
private noncomputable def fr79:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 4)) (.mul 4 (.add (.sub (.v 5) (.v 0)) (.v 6))))
private noncomputable def fr80:FQ.R:=.le (.k 23) (.v 1)
private noncomputable def fr81:FQ.R:=.le (.k 0) (.neg (.v 5))
private noncomputable def fr82:FQ.R:=.le (.k 0) (.sub (.k 32) (.v 8))
private noncomputable def fr83:FQ.R:=.le (.k 0) (.sub (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 9))) (.mul 5 (.v 3)))
private noncomputable def fr84:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 32))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.sub (.v 3) (.mul 2 (.v 8)))
private noncomputable def fr86:FQ.R:=.le (.k 0) (.sub (.sub (.mul 30 (.v 6)) (.mul 15 (.v 3))) (.mul 12 (.v 8)))
private noncomputable def fr87:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 1)) (.v 4)) (.mul 4 (.v 5))) (.v 9))
private noncomputable def fr88:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 3)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 5 (.v 4))) (.k 2)) (.mul 5 (.v 9)))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 0)) (.v 1)) (.k 4))
private noncomputable def fr90:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def fr91:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 1) (.mul 2 (.v 4))) (.v 2)) (.v 5))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.sub (.mul 4 (.add (.sub (.v 0) (.v 5)) (.v 1))) (.mul 5 (.v 4)))
private noncomputable def fr93:FQ.R:=.le (.k 23) (.v 0)
private noncomputable def fr94:FQ.R:=.lt (.v 1) (.k 12)
private noncomputable def fr95:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 32))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 5))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 7) (.mul 2 (.v 6))) (.v 2)) (.v 3))
private noncomputable def fr98:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 6)) (.mul 4 (.add (.sub (.v 0) (.v 3)) (.v 7))))
private noncomputable def fr99:FQ.R:=.le (.k 12) (.v 8)
private noncomputable def fr100:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 8)))
private noncomputable def fr101:FQ.R:=.le (.k 0) (.sub (.k 32) (.v 9))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 2 (.v 0)) (.v 10)) (.mul 4 (.v 5))) (.mul 3 (.v 4)))
private noncomputable def fr103:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 3))
private noncomputable def fr104:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 10) (.mul 2 (.v 3))) (.v 11)) (.v 1))
private noncomputable def fr105:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 3)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 10))))
private noncomputable def fr106:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 5))
private noncomputable def fr107:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 0) (.v 1)) (.v 9)) (.mul 2 (.v 3)))
private noncomputable def fr108:FQ.R:=.lt (.v 0) (.k 43)
private noncomputable def fr109:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 64))
private noncomputable def fr110:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 2))
private noncomputable def fr111:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul 2 (.v 3))) (.v 6)) (.v 0))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.mul 2 (.v 0)) (.mul 8 (.v 1))) (.mul 4 (.v 2))) (.mul (-6) (.v 3))) (.mul 2 (.v 4))) (.mul (-12) (.v 5))) (.mul 4 (.v 6))) (.mul 1 (.v 7))))
private noncomputable def fr113:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 0)) (.mul 2 (.v 8))) (.v 1)) (.mul 6 (.v 4)))
private noncomputable def fr114:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 64))
private noncomputable def fr115:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 4))
private noncomputable def fr116:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr117:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 64))
private noncomputable def fr118:FQ.R:=.le (.k 43) (.v 1)
private noncomputable def fr119:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 8) (.mul 2 (.v 3))) (.v 9)) (.v 1))
private noncomputable def fr120:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 3) (.v 0)) (.v 1)) (.v 8))
private noncomputable def fr121:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 5))
private noncomputable def fr122:FQ.R:=.lt (.v 0) (.k 41)
private noncomputable def fr123:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 2 (.v 0)) (.v 4)) (.mul 4 (.v 5))) (.mul 3 (.v 1)))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr125:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 4) (.mul 2 (.v 3))) (.v 6)) (.v 7))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.sub (.mul 4 (.add (.sub (.v 0) (.v 7)) (.v 4))) (.mul 5 (.v 3)))
private noncomputable def fr127:FQ.R:=.le (.k 41) (.v 0)
private noncomputable def fr128:FQ.R:=.lt (.v 1) (.k 45)
private noncomputable def fr129:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 4) (.mul 2 (.v 3))) (.v 5)) (.v 1))
private noncomputable def fr130:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 3)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 4))))
private noncomputable def fr131:FQ.R:=.le (.k 45) (.v 0)
private noncomputable def fr132:FQ.R:=.lt (.v 1) (.k 1)
private noncomputable def fr133:FQ.R:=.lt (.v 2) (.k 42)
private noncomputable def fr134:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 64))
private noncomputable def fr135:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 2 (.v 2)) (.v 5)) (.mul 4 (.v 6))) (.mul 3 (.v 1)))
private noncomputable def fr136:FQ.R:=.le (.k 0) (.sub (.mul 4 (.add (.sub (.v 2) (.v 0)) (.v 5))) (.mul 5 (.v 4)))
private noncomputable def fr137:FQ.R:=.le (.k 42) (.v 0)
private noncomputable def fr138:FQ.R:=.lt (.v 8) (.k 23)
private noncomputable def fr139:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 8))))
private noncomputable def fr140:FQ.R:=.le (.k 0) (.neg (.sub (.v 9) (.k 64)))
private noncomputable def fr141:FQ.R:=.le (.k 23) (.v 8)
private noncomputable def fr142:FQ.R:=.le (.k 0) (.sub (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 10))) (.mul 5 (.v 3)))
private noncomputable def fr143:FQ.R:=.le (.k 45) (.v 1)
private noncomputable def fr144:FQ.R:=.le (.k 0) (.neg (.sub (.v 8) (.k 64)))
private noncomputable def fr145:FQ.R:=.lt (.v 0) (.k 44)
private noncomputable def fr146:FQ.R:=.le (.k 44) (.v 0)
private noncomputable def fr147:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def fr148:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 10) (.mul 2 (.v 3))) (.v 8)) (.v 1))
private noncomputable def fr149:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 5))
private noncomputable def fr150:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 0)) (.v 8)) (.k 4))
private noncomputable def fr151:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 1))
private noncomputable def fr152:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 64))
private noncomputable def fr153:FQ.R:=.le (.k 0) (.sub (.v 3) (.mul 2 (.v 10)))
private noncomputable def fr154:FQ.R:=.le (.k 0) (.sub (.sub (.mul 30 (.v 6)) (.mul 15 (.v 3))) (.mul 12 (.v 10)))
private noncomputable def fr155:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.mul 16 (.v 0)) (.mul 95 (.v 1))) (.mul (-19) (.v 2))) (.mul (-66) (.v 3))) (.mul 16 (.v 4))) (.mul (-135) (.v 5))) (.mul 40 (.v 6))) (.mul 11 (.v 7))))
private noncomputable def fr156:FQ.R:=.lt (.v 0) (.k 45)
private noncomputable def fr157:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 2 (.v 4)) (.v 5)) (.mul 4 (.v 6))) (.mul 3 (.v 1)))
private noncomputable def fr158:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul 2 (.v 3))) (.v 7)) (.v 0))
private noncomputable def fr159:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 3)) (.mul 4 (.add (.sub (.v 4) (.v 0)) (.v 5))))
private noncomputable def fr160:FQ.R:=.lt (.v 0) (.k 42)
private noncomputable def fr161:FQ.R:=.lt (.v 4) (.k 1)
private noncomputable def fr162:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.mul 3 (.v 0)) (.mul 18 (.v 1))) (.mul (-20) (.v 2))) (.mul (-12) (.v 3))) (.mul 3 (.v 4))) (.mul (-42) (.v 5))) (.mul 8 (.v 6))) (.mul 2 (.v 7))))
private noncomputable def fr163:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.mul 25 (.v 0)) (.mul 156 (.v 1))) (.mul 43 (.v 2))) (.mul (-108) (.v 3))) (.mul 151 (.v 4))) (.mul (-220) (.v 5))) (.mul 66 (.v 6))) (.mul 18 (.v 7))))
private noncomputable def fr164:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 128))
private noncomputable def fr165:FQ.R:=.lt (.v 1) (.k 90)
private noncomputable def fr166:FQ.R:=.le (.k 90) (.v 1)
private noncomputable def fr167:FQ.R:=.lt (.v 0) (.k 84)
private noncomputable def fr168:FQ.R:=.le (.k 0) (.neg (.sub (.v 8) (.k 128)))
private noncomputable def fr169:FQ.R:=.le (.k 84) (.v 0)
private noncomputable def fr170:FQ.R:=.lt (.v 1) (.k 91)
private noncomputable def fr171:FQ.R:=.le (.k 91) (.v 1)
private noncomputable def fr172:FQ.R:=.lt (.v 8) (.k 46)
private noncomputable def fr173:FQ.R:=.le (.k 0) (.neg (.sub (.v 9) (.k 128)))
private noncomputable def fr174:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr175:FQ.R:=.lt (.v 8) (.k 2)
private noncomputable def fr176:FQ.R:=.le (.k 46) (.v 9)
private noncomputable def fr177:FQ.R:=.le (.k 0) (.neg (.sub (.v 10) (.k 128)))
private noncomputable def fr178:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 11) (.mul 2 (.v 3))) (.v 8)) (.v 1)))
private noncomputable def fr179:FQ.R:=.le (.k 0) (.sub (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 11))) (.mul 5 (.v 3)))
private noncomputable def fr180:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fr181:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.mul 15 (.v 0)) (.mul 97 (.v 1))) (.mul (-108) (.v 2))) (.mul (-66) (.v 3))) (.mul 101 (.v 4))) (.mul (-136) (.v 5))) (.mul 40 (.v 6))) (.mul 11 (.v 7))))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 1))
private noncomputable def fr183:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 128))
private noncomputable def fr184:FQ.R:=.lt (.v 0) (.k 171)
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 256))
private noncomputable def fr186:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.mul 15 (.v 0)) (.mul 96 (.v 1))) (.mul (-60) (.v 2))) (.mul (-66) (.v 3))) (.mul 98 (.v 4))) (.mul (-134) (.v 5))) (.mul 40 (.v 6))) (.mul 11 (.v 7))))
private noncomputable def fr187:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 256))
private noncomputable def fr188:FQ.R:=.lt (.v 8) (.k 333)
private noncomputable def fr189:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 256))
private noncomputable def fr190:FQ.R:=.lt (.v 0) (.k 179)
private noncomputable def fr191:FQ.R:=.le (.k 179) (.v 0)
private noncomputable def fr192:FQ.R:=.lt (.v 1) (.k 166)
private noncomputable def fr193:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 256))
private noncomputable def fr194:FQ.R:=.le (.k 0) (.sub (.mul 4 (.add (.sub (.v 1) (.v 0)) (.v 5))) (.mul 5 (.v 4)))
private noncomputable def fr195:FQ.R:=.le (.k 333) (.v 0)
private noncomputable def fr196:FQ.R:=.lt (.v 2) (.k 90)
private noncomputable def fr197:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 3) (.v 4)) (.mul 2 (.v 2))))
private noncomputable def fr198:FQ.R:=.le (.k 0) (.neg (.sub (.v 5) (.k 256)))
private noncomputable def fr199:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 2 (.v 6)) (.v 0)) (.mul 4 (.v 7))) (.mul 3 (.v 1)))
private noncomputable def fr200:FQ.R:=.le (.k 333) (.v 8)
private noncomputable def fr201:FQ.R:=.le (.k 90) (.v 9)
private noncomputable def fr202:FQ.R:=.le (.k 0) (.neg (.sub (.v 10) (.k 256)))
private noncomputable def fr203:FQ.R:=.le (.k 166) (.v 0)
private noncomputable def fr204:FQ.R:=.le (.k 0) (.neg (.sub (.v 8) (.k 256)))
private noncomputable def fr205:FQ.R:=.le (.k 171) (.v 1)
private noncomputable def fr206:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.mul 52 (.v 0)) (.mul 342 (.v 1))) (.mul (-318) (.v 2))) (.mul (-234) (.v 3))) (.mul 52 (.v 4))) (.mul (-477) (.v 5))) (.mul 142 (.v 6))) (.mul 39 (.v 7))))
private noncomputable def fr207:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 512))
private noncomputable def fr208:FQ.R:=.lt (.v 0) (.k 332)
private noncomputable def fr209:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 512))
private noncomputable def fr210:FQ.R:=.le (.k 332) (.v 0)
private noncomputable def fr211:FQ.R:=.lt (.v 1) (.k 179)
private noncomputable def fr212:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 2) (.v 3)) (.mul 2 (.v 1))))
private noncomputable def fr213:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 512))
private noncomputable def fr214:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 6) (.mul 2 (.v 5))) (.v 7)) (.v 2))
private noncomputable def fr215:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 5)) (.mul 4 (.add (.sub (.v 0) (.v 2)) (.v 6))))
private noncomputable def fr216:FQ.R:=.le (.k 1) (.v 2)
private noncomputable def fr217:FQ.R:=.le (.k 179) (.v 8)
private noncomputable def fr218:FQ.R:=.le (.k 0) (.neg (.sub (.v 9) (.k 512)))
private noncomputable def fr219:FQ.R:=.lt (.v 0) (.k 180)
private noncomputable def fr220:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 1)) (.v 2)) (.k 4))
private noncomputable def fr221:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 1))
private noncomputable def fr222:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 0))))
private noncomputable def fr223:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 512))
private noncomputable def fr224:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 6))
private noncomputable def fr225:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 2) (.mul 2 (.v 7))) (.v 3)) (.v 4))
private noncomputable def fr226:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 7)) (.mul 4 (.add (.sub (.v 1) (.v 4)) (.v 2))))
private noncomputable def fr227:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 5))
private noncomputable def fr228:FQ.R:=.le (.k 180) (.v 8)
private noncomputable def fr229:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 9))
private noncomputable def fr230:FQ.R:=.le (.k 0) (.neg (.sub (.v 10) (.k 512)))
private noncomputable def fr231:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 11) (.mul 2 (.v 3))) (.v 9)) (.v 1)))
private noncomputable def fr232:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.mul 11 (.v 0)) (.mul 70 (.v 1))) (.mul (-81) (.v 2))) (.mul (-48) (.v 3))) (.mul 11 (.v 4))) (.mul (-98) (.v 5))) (.mul 30 (.v 6))) (.mul 8 (.v 7))))
private noncomputable def fr233:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 1024))
private noncomputable def frc0:List FQ.C:=[⟨[fr8,fr9],[1,1]⟩,⟨[fr8,fr9],[1,1]⟩,⟨[fr8,fr9],[1,1]⟩,⟨[fr8,fr9],[1,1]⟩,⟨[fr8,fr9],[1,1]⟩,⟨[fr8,fr9],[1,1]⟩,⟨[fr8,fr9],[1,1]⟩,⟨[fr8,fr9],[1,1]⟩,⟨[fr8,fr9],[1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr71,fr89,fr90,fr74,fr75,fr91,fr92],[20,8,4,13,13,4,1]⟩,⟨[fr127,fr128,fr109,fr110,fr129,fr130,fr124],[4,8,3,3,4,1,4]⟩,⟨[fr145,fr89,fr90,fr134,fr75,fr91,fr92],[20,8,4,13,13,4,1]⟩]
private theorem frk1:FQ.allOk 6 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7],[3,1,2,4,1,1,1,2]⟩,⟨[fr44,fr45,fr19,fr46,fr47,fr6,fr48,fr49],[4,12,12,5,4,16,1,5]⟩,⟨[fr108,fr1,fr109,fr110,fr3,fr111,fr5,fr6],[3,1,2,2,4,1,1,1]⟩,⟨[fr131,fr132,fr133,fr134,fr75,fr135,fr6,fr136],[4,12,12,5,5,4,16,1]⟩,⟨[fr108,fr1,fr109,fr110,fr3,fr111,fr5,fr6],[3,1,2,2,4,1,1,1]⟩,⟨[fr184,fr1,fr185,fr110,fr3,fr111,fr5,fr6],[3,1,2,2,4,1,1,1]⟩,⟨[fr191,fr192,fr19,fr193,fr75,fr47,fr6,fr194],[4,12,12,5,5,4,16,1]⟩]
private theorem frk2:FQ.allOk 7 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr93,fr94,fr90,fr38,fr95,fr96,fr97,fr98,fr43],[4,16,4,8,3,3,4,1,8]⟩,⟨[fr122,fr1,fr109,fr110,fr123,fr124,fr125,fr126,fr6],[20,24,13,13,8,32,4,1,4]⟩,⟨[fr156,fr1,fr109,fr110,fr157,fr6,fr158,fr159,fr30],[10,6,7,7,2,8,6,1,6]⟩,⟨[fr190,fr1,fr185,fr110,fr157,fr6,fr158,fr159,fr30],[10,6,7,7,2,8,6,1,6]⟩,⟨[fr208,fr1,fr209,fr110,fr123,fr124,fr125,fr126,fr6],[20,24,13,13,8,32,4,1,4]⟩,⟨[fr210,fr211,fr212,fr213,fr64,fr214,fr215,fr69,fr30],[4,16,8,3,3,4,1,8,4]⟩,⟨[fr219,fr220,fr221,fr222,fr223,fr224,fr225,fr226,fr227],[20,2,6,10,7,7,6,1,10]⟩]
private theorem frk3:FQ.allOk 8 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr35,fr36,fr37,fr38,fr39,fr40,fr30,fr41,fr42,fr43],[6,8,6,4,5,2,8,5,1,4]⟩,⟨[fr112,fr127,fr143,fr50,fr6,fr81,fr144,fr23,fr53,fr115],[1,2,8,6,4,12,7,1,6,4]⟩,⟨[fr155,fr143,fr127,fr50,fr6,fr81,fr144,fr23,fr53,fr19],[1,95,16,16,40,135,77,11,66,19]⟩,⟨[fr195,fr132,fr196,fr197,fr198,fr199,fr30,fr41,fr42,fr43],[6,6,8,4,5,2,8,5,1,4]⟩]
private theorem frk4:FQ.allOk 9 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr1,fr62,fr63,fr64,fr65,fr66,fr67,fr68,fr69,fr70],[20,6,10,7,7,2,8,6,1,10,6]⟩,⟨[fr71,fr72,fr73,fr74,fr75,fr76,fr30,fr77,fr78,fr79,fr70],[16,12,6,7,7,2,8,6,6,1,6]⟩,⟨[fr10,fr80,fr3,fr6,fr81,fr82,fr22,fr23,fr53,fr83,fr19],[3,911,636,360,1033,638,44,99,539,11,537]⟩,⟨[fr112,fr118,fr6,fr11,fr115,fr119,fr120,fr30,fr121],[1,2,4,2,4,4,2,1,4]⟩,⟨[fr155,fr118,fr43,fr6,fr11,fr119,fr120,fr30,fr121,fr34,fr19],[2,49,76,80,41,91,50,22,91,15,38]⟩,⟨[fr155,fr143,fr122,fr43,fr6,fr21,fr22,fr23,fr124,fr83,fr19],[5,783,844,844,200,55,308,55,557,77,95]⟩,⟨[fr155,fr143,fr160,fr161,fr6,fr21,fr22,fr23,fr124,fr83,fr19],[5,783,844,844,200,55,308,55,557,77,95]⟩,⟨[fr181,fr166,fr3,fr6,fr81,fr168,fr22,fr23,fr53,fr83,fr19],[4,408,344,160,464,283,20,44,239,5,432]⟩]
private theorem frk5:FQ.allOk 10 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr10,fr3,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19,fr20],[5,353,110,165,420,20,707,217,76,707,743,915]⟩,⟨[fr10,fr6,fr21,fr22,fr23,fr24,fr25,fr26,fr18,fr19,fr27,fr28],[6,720,868,512,198,149,1123,190,370,1074,753,670]⟩,⟨[fr10,fr3,fr6,fr21,fr22,fr25,fr29,fr30,fr18,fr19,fr27,fr28],[5,149,600,298,377,911,534,165,507,895,404,298]⟩,⟨[fr10,fr31,fr3,fr6,fr32,fr12,fr15,fr33,fr18,fr34,fr19,fr20],[1,377,326,120,523,33,333,11,333,70,179,490]⟩,⟨[fr10,fr50,fr51,fr6,fr52,fr23,fr53,fr25,fr54,fr18,fr34,fr19],[8,4116,1508,960,981,264,717,1156,289,1156,2068,1432]⟩,⟨[fr10,fr55,fr56,fr6,fr57,fr58,fr11,fr59,fr60,fr61,fr34,fr19],[14,3338,4052,1680,2026,5759,1318,462,5297,505,370,480]⟩,⟨[fr10,fr3,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19,fr20],[5,353,110,165,420,20,707,217,76,707,743,915]⟩,⟨[fr10,fr3,fr84,fr22,fr23,fr85,fr86,fr25,fr87,fr88,fr18,fr19],[5,353,915,110,165,420,20,707,217,76,707,743]⟩,⟨[fr10,fr3,fr84,fr22,fr23,fr85,fr86,fr25,fr87,fr88,fr18,fr19],[5,353,915,110,165,420,20,707,217,76,707,743]⟩,⟨[fr10,fr72,fr3,fr6,fr21,fr23,fr25,fr87,fr88,fr107,fr18,fr19],[20,610,2288,2400,660,660,1952,1527,261,880,1952,3058]⟩,⟨[fr112,fr113,fr114,fr11,fr12,fr13,fr14,fr115,fr15,fr16,fr116,fr27],[105,15,603,75,105,270,14,345,345,240,75,345]⟩,⟨[fr112,fr43,fr6,fr117,fr21,fr22,fr23,fr115,fr25,fr26,fr18,fr27],[10,12,40,27,37,24,10,40,52,7,24,28]⟩,⟨[fr112,fr141,fr6,fr81,fr100,fr140,fr102,fr12,fr103,fr142,fr116],[6,104,24,56,52,37,4,6,31,1,76]⟩,⟨[fr112,fr113,fr114,fr12,fr13,fr14,fr115,fr15,fr16,fr33,fr116,fr27],[330,90,1788,330,795,44,870,870,990,75,450,870]⟩,⟨[fr112,fr113,fr114,fr12,fr13,fr14,fr115,fr15,fr16,fr33,fr116,fr27],[330,90,1788,330,795,44,870,870,990,75,450,870]⟩,⟨[fr112,fr146,fr3,fr6,fr147,fr140,fr12,fr103,fr148,fr105,fr149,fr116],[1,6,2,4,8,4,1,3,4,1,12,4]⟩,⟨[fr112,fr150,fr151,fr152,fr59,fr153,fr154,fr115,fr119,fr16,fr33,fr116],[15,9,42,87,15,39,2,15,42,45,3,45]⟩,⟨[fr112,fr118,fr6,fr144,fr23,fr115,fr25,fr87,fr107,fr116,fr27],[1,3,4,1,1,1,1,3,2,3,1]⟩,⟨[fr155,fr43,fr117,fr22,fr23,fr85,fr86,fr25,fr87,fr88,fr19,fr27],[12,470,732,96,132,336,16,470,309,13,202,470]⟩,⟨[fr155,fr43,fr6,fr117,fr21,fr22,fr23,fr25,fr26,fr18,fr19,fr27],[10,602,400,347,457,254,110,602,87,334,190,268]⟩,⟨[fr155,fr137,fr3,fr6,fr81,fr144,fr23,fr53,fr25,fr54,fr18,fr19],[8,508,128,320,700,331,88,243,380,95,380,152]⟩,⟨[fr155,fr43,fr117,fr23,fr85,fr86,fr25,fr87,fr88,fr83,fr19,fr27],[36,1154,2100,396,960,48,1154,1215,103,144,478,1154]⟩,⟨[fr155,fr6,fr150,fr140,fr32,fr11,fr12,fr15,fr61,fr18,fr34,fr19],[70,2800,870,7,763,908,770,4214,609,4214,1604,1330]⟩,⟨[fr155,fr118,fr43,fr6,fr144,fr23,fr25,fr87,fr107,fr18,fr19,fr27],[1,28,17,40,11,11,17,33,16,3,19,14]⟩,⟨[fr162,fr117,fr22,fr23,fr85,fr86,fr25,fr87,fr18,fr34,fr19],[30,396,45,60,180,8,210,165,210,210,600]⟩,⟨[fr162,fr6,fr117,fr21,fr22,fr23,fr25,fr26,fr18,fr34,fr19],[20,160,143,183,96,40,228,33,228,228,400]⟩,⟨[fr162,fr6,fr117,fr21,fr22,fr25,fr29,fr30,fr18,fr34,fr19],[5,40,21,21,24,57,33,10,57,57,100]⟩,⟨[fr162,fr6,fr117,fr21,fr22,fr23,fr25,fr54,fr18,fr34,fr19],[20,160,11,51,96,40,228,33,228,228,400]⟩,⟨[fr162,fr6,fr117,fr21,fr23,fr25,fr87,fr107,fr18,fr34,fr19],[1,8,2,4,2,5,8,3,5,5,20]⟩,⟨[fr163,fr3,fr164,fr22,fr23,fr85,fr86,fr25,fr87,fr88,fr116,fr27],[90,5590,8976,1125,1620,4110,198,5750,3825,160,4190,5750]⟩,⟨[fr163,fr6,fr164,fr21,fr22,fr23,fr24,fr25,fr26,fr18,fr116,fr27],[12,792,737,953,604,216,274,1238,227,224,516,1014]⟩,⟨[fr163,fr3,fr6,fr164,fr21,fr22,fr25,fr29,fr30,fr18,fr116,fr27],[5,137,330,159,159,206,493,287,90,276,215,217]⟩,⟨[fr163,fr165,fr6,fr164,fr21,fr22,fr23,fr124,fr115,fr25,fr54,fr27],[12,1408,792,979,1195,776,216,464,516,2028,313,2028]⟩,⟨[fr163,fr166,fr167,fr6,fr168,fr22,fr23,fr124,fr115,fr25,fr83,fr27],[9,1334,1195,594,162,582,162,348,387,326,64,326]⟩,⟨[fr163,fr169,fr170,fr3,fr6,fr164,fr21,fr23,fr25,fr54,fr18,fr116],[1,245,284,151,66,39,57,18,220,55,220,43]⟩,⟨[fr163,fr3,fr164,fr22,fr23,fr85,fr86,fr25,fr87,fr54,fr116,fr27],[10,550,1024,205,180,470,22,710,345,40,430,710]⟩]
private theorem frk6:FQ.allOk 11 frc6=true:=by decide +kernel
private noncomputable def frc7:List FQ.C:=[⟨[fr163,fr180,fr3,fr6,fr173,fr32,fr102,fr12,fr148,fr105,fr34,fr116],[20,1972,1652,1320,11,349,824,360,1972,287,1104,860]⟩,⟨[fr163,fr3,fr6,fr164,fr21,fr23,fr25,fr87,fr88,fr107,fr116,fr27],[9,659,594,102,264,162,475,495,41,225,469,475]⟩,⟨[fr181,fr3,fr164,fr22,fr23,fr85,fr86,fr25,fr87,fr88,fr18,fr19],[30,1156,1870,225,330,860,40,1424,439,152,1424,2936]⟩,⟨[fr181,fr6,fr164,fr21,fr22,fr23,fr24,fr25,fr26,fr18,fr19,fr27],[12,480,487,619,404,132,248,784,157,16,1296,768]⟩,⟨[fr181,fr3,fr6,fr164,fr21,fr22,fr25,fr29,fr30,fr18,fr19,fr27],[5,124,200,103,103,127,306,179,55,172,540,134]⟩,⟨[fr181,fr165,fr6,fr164,fr21,fr22,fr23,fr25,fr54,fr18,fr19,fr27],[12,496,480,355,487,404,132,1032,157,16,1296,1016]⟩,⟨[fr181,fr3,fr164,fr22,fr23,fr85,fr86,fr25,fr88,fr54,fr18,fr19],[228,5976,15090,4344,2508,6975,304,13632,804,1317,13632,23016]⟩,⟨[fr181,fr3,fr6,fr182,fr183,fr32,fr102,fr12,fr148,fr105,fr149,fr19],[20,496,800,536,13,233,508,220,1224,179,688,2160]⟩,⟨[fr181,fr3,fr6,fr164,fr21,fr23,fr25,fr87,fr88,fr107,fr18,fr19],[15,698,600,115,280,165,592,362,91,225,592,1438]⟩,⟨[fr186,fr3,fr187,fr22,fr23,fr85,fr86,fr25,fr87,fr88,fr18,fr19],[30,1074,1830,225,330,840,40,1416,426,153,1416,1494]⟩,⟨[fr186,fr6,fr187,fr21,fr22,fr23,fr24,fr25,fr26,fr18,fr19,fr27],[12,480,469,601,392,132,224,772,151,40,720,732]⟩,⟨[fr186,fr3,fr6,fr187,fr21,fr22,fr25,fr29,fr30,fr18,fr19,fr27],[5,112,200,99,99,126,303,177,55,166,300,137]⟩,⟨[fr186,fr188,fr3,fr6,fr189,fr32,fr12,fr15,fr33,fr18,fr34,fr19],[4,504,484,160,655,699,44,444,15,444,92,240]⟩,⟨[fr186,fr200,fr161,fr201,fr6,fr57,fr202,fr11,fr59,fr60,fr61,fr19],[2,171,5,176,80,88,284,67,22,262,26,32]⟩,⟨[fr186,fr203,fr50,fr6,fr204,fr23,fr53,fr25,fr54,fr18,fr34,fr19],[1,63,184,40,41,11,30,48,12,48,86,60]⟩,⟨[fr186,fr3,fr187,fr22,fr23,fr85,fr86,fr25,fr87,fr88,fr18,fr19],[30,1074,1830,225,330,840,40,1416,426,153,1416,1494]⟩,⟨[fr186,fr205,fr3,fr6,fr21,fr23,fr25,fr87,fr88,fr107,fr18,fr19],[20,210,1016,800,220,220,644,509,87,300,644,1026]⟩,⟨[fr206,fr43,fr207,fr22,fr23,fr85,fr86,fr25,fr87,fr88,fr19,fr27],[180,25090,39084,4680,7020,17940,852,25090,16785,725,55790,25090]⟩,⟨[fr206,fr43,fr6,fr207,fr21,fr22,fr23,fr25,fr26,fr34,fr19,fr27],[5,477,710,633,828,446,195,1078,158,601,1590,1078]⟩,⟨[fr206,fr43,fr6,fr207,fr21,fr22,fr25,fr29,fr30,fr18,fr19,fr27],[5,1078,710,354,354,446,1078,632,195,601,1590,477]⟩,⟨[fr206,fr37,fr6,fr207,fr21,fr22,fr23,fr115,fr25,fr54,fr18,fr27],[5,2668,710,1,196,446,195,1078,1078,158,601,477]⟩,⟨[fr206,fr216,fr217,fr6,fr81,fr100,fr218,fr102,fr12,fr103,fr142],[3,124,2156,426,1223,1078,754,52,117,637,13]⟩,⟨[fr206,fr43,fr207,fr23,fr85,fr86,fr25,fr87,fr88,fr83,fr19,fr27],[180,20930,37524,7020,17160,852,20930,21465,1765,2340,53710,20930]⟩,⟨[fr206,fr43,fr6,fr207,fr21,fr23,fr25,fr87,fr88,fr107,fr19,fr27],[36,4186,5112,876,2280,1404,4186,4293,353,1872,10742,4186]⟩,⟨[fr232,fr43,fr233,fr22,fr23,fr85,fr86,fr25,fr87,fr88,fr19,fr27],[6,172,276,33,48,126,6,172,114,5,476,172]⟩,⟨[fr232,fr43,fr6,fr233,fr21,fr22,fr23,fr25,fr26,fr34,fr19,fr27],[20,396,600,519,679,368,160,884,129,488,1620,884]⟩,⟨[fr232,fr43,fr6,fr233,fr21,fr22,fr25,fr29,fr30,fr34,fr19,fr27],[5,99,150,73,73,92,221,129,40,122,405,221]⟩,⟨[fr232,fr43,fr6,fr233,fr21,fr22,fr23,fr25,fr54,fr18,fr19,fr27],[20,884,600,3,163,368,160,884,129,488,1620,396]⟩,⟨[fr232,fr43,fr6,fr233,fr21,fr23,fr25,fr87,fr88,fr107,fr19,fr27],[18,428,540,96,240,144,428,441,37,198,1384,428]⟩]
private theorem frk7:FQ.allOk 11 frc7=true:=by decide +kernel
private noncomputable def frc8:List FQ.C:=[⟨[fr10,fr99,fr3,fr6,fr100,fr101,fr102,fr12,fr103,fr104,fr105,fr106,fr34],[5,1790,1535,600,895,627,198,165,462,374,44,374,849]⟩,⟨[fr112,fr137,fr138,fr3,fr6,fr81,fr139,fr140,fr12,fr104,fr105,fr106,fr19],[1,10,16,2,4,4,8,1,1,8,2,8,4]⟩,⟨[fr163,fr171,fr172,fr3,fr6,fr139,fr173,fr102,fr12,fr104,fr105,fr106,fr174],[14,951,1204,593,924,602,252,507,252,1171,166,1052,119]⟩,⟨[fr163,fr175,fr176,fr3,fr6,fr57,fr177,fr59,fr60,fr178,fr179,fr34,fr116],[4,100,1648,1484,264,824,579,72,507,100,25,880,996]⟩,⟨[fr206,fr216,fr228,fr3,fr6,fr229,fr100,fr230,fr59,fr60,fr231,fr179,fr121],[1,128,892,52,142,529,446,312,39,273,52,13,477]⟩]
private theorem frk8:FQ.allOk 12 frc8=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}
theorem WallPoint6434.main65 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w)
  (size:H=16∨H=32∨H=64∨128≤H) (sz:sizes65 H) (hd:16∣H)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (hwr:r<w) (we:w=2*G+a-r)
  (w1:w≤2*r+i-4*v) (w2:w-3*i≤2*K)
  (w5:5*w≤4*G+4*r-2*e+5*i+2) (ei:i=1 → e=1)
  (l0 : -H≤L)
  (g1:G=H → 4*(K-r+w)≤G∨(K-r+w=G∧0≤L) ∨
   4*(K-r+w)=5*G∨2*G≤K-r+w) :
  wallPrice65 H K r w G e c L i v:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 refine ⟨fun ht=>?_,fun ht=>⟨?_,?_,?_⟩,fun ht=>⟨?_,?_⟩,fun ht=>?_,fun ht=>?_,fun ht=>?_⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u9 : 0≤H-16 := by clear * - hH;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤16-H ∨ 0≤H-32 ∧ 0≤32-H := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u23 : 0≤w-r-1 := by clear * - hwr;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((44)*K+(289)*r+(-179)*e+(-198)*G+(256)*i+(-403)*v+(120)*c+(33)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (11) with hh0|hh0
  ·exact FQ.f7 frk2 0 ⟨hh0,u1,u17,u2,u24.1,u25,u8,u9,trivial⟩
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·exact FQ.f2 frk0 0 ⟨u21.2,u27,trivial⟩
    ·exact FQ.f11 frk6 0 ⟨bad,u0,u18,u19,u21.1,u21.2.2,u24.1,u25,u26,u28,u5,u9,trivial⟩
   ·exact FQ.f11 frk6 1 ⟨bad,u11,u17,u18,u19,u23,u24.1,u27,u28,u5,u8,u9,trivial⟩
   ·exact FQ.f11 frk6 2 ⟨bad,u0,u11,u17,u18,u24.1,u27.2.1,u27.2.2,u28,u5,u8,u9,trivial⟩
   ·rcases lt_or_ge w (21) with hh2|hh2
    ·exact FQ.f11 frk6 3 ⟨bad,hh2,u0,u11,u17,u19,u24.1,u27.1,u28,u3,u5,u9,trivial⟩
    ·rcases u16 with u16|u16
     ·rcases u21 with u21|u21
      ·rcases lt_or_ge ((r-e)/2) (6) with hh6|hh6
       ·rcases lt_or_ge i (1) with hh7|hh7
        ·exact FQ.f9 frk4 0 ⟨hh2,hh6,hh7,u14.2,u16,u18,u2,u21.2,u27.2,u5,trivial⟩
        ·rcases lt_or_ge K (10) with hh8|hh8
         ·exact FQ.f7 frk2 1 ⟨hh0,hh8,u1,u17,u18,u2,u27.1,u9,trivial⟩
         ·exact FQ.f11 frk6 4 ⟨bad,hh7,hh8,u11,u16,u19,u21.2,u24.1,u27.2,u28,u3,u5,trivial⟩
       ·exact FQ.f11 frk6 5 ⟨bad,hh2,hh6,u11,u14.1,u16,u18,u19,u21.2,u27.2,u3,u5,trivial⟩
      ·exact FQ.f11 frk6 6 ⟨bad,u0,u18,u19,u21.1,u21.2.2,u24.1,u25,u26,u28,u5,u9,trivial⟩
     ·rcases lt_or_ge r (23) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (11) with hh5|hh5
       ·exact FQ.f10 frk5 0 ⟨hh5,u1,u14.2,u16.1,u17,u18,u2,u24.1,u27.2,u5,u8,trivial⟩
       ·exact FQ.f10 frk5 1 ⟨hh4,hh5,u14.1,u16.1,u17,u18,u2,u22,u24.1,u27.2,u8,trivial⟩
      ·rcases u13 with u13|u13
       ·rcases u21 with u21|u21
        ·exact FQ.f10 frk5 2 ⟨bad,hh4,u0,u11,u13,u16.2,u18,u19,u21.2,u27.1,u5,trivial⟩
        ·exact FQ.f11 frk6 7 ⟨bad,u0,u16.1,u18,u19,u21.1,u21.2.2,u24.1,u25,u26,u28,u5,trivial⟩
       ·rcases lt_or_ge K (23) with hh6|hh6
        ·exact FQ.f6 frk1 0 ⟨hh6,u13.1,u13.2.1,u16.1,u17,u24.1,u27.1,trivial⟩
        ·rcases lt_or_ge ((r-e)/2) (12) with hh7|hh7
         ·exact FQ.f8 frk3 0 ⟨hh6,hh7,u13.2.1,u14.2,u16.1,u17,u24.1,u27.2,u5,trivial⟩
         ·rcases u21 with u21|u21
          ·exact FQ.f12 frk8 0 ⟨bad,hh7,u0,u11,u14.1,u16.2,u18,u19,u21.2,u24.1,u27.2,u28,u3,trivial⟩
          ·exact FQ.f11 frk6 8 ⟨bad,u0,u16.1,u18,u19,u21.1,u21.2.2,u24.1,u25,u26,u28,u5,trivial⟩
   ·exact FQ.f11 frk6 9 ⟨bad,hh0,u0,u11,u17,u19,u24.1,u25,u26,u27,u28,u5,trivial⟩
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((2)*K+(8)*r+(4)*e+(-6)*G+(2)*i+(-12)*v+(4)*c+(1)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (43) with hh0|hh0
  ·exact FQ.f7 frk2 2 ⟨hh0,u1,u16.1,u17,u2,u24.1,u25,u8,trivial⟩
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·exact FQ.f2 frk0 1 ⟨u21.2,u27,trivial⟩
    ·exact FQ.f11 frk6 10 ⟨bad,u10,u16.1,u18,u19,u21.1,u21.2.2,u22,u24.1,u25,u4,u8,trivial⟩
   ·exact FQ.f11 frk6 11 ⟨bad,u1,u11,u16.1,u17,u18,u19,u22,u24.1,u27,u28,u8,trivial⟩
   ·exact FQ.f10 frk5 3 ⟨bad,hh0,u11,u18,u22,u24.1,u27.2.1,u27.2.2,u28,trivial⟩
   ·rcases lt_or_ge K (41) with hh2|hh2
    ·exact FQ.f8 frk3 1 ⟨hh2,u1,u16.1,u17,u18,u2,u24.1,u27.1,u8,trivial⟩
    ·rcases lt_or_ge r (45) with hh3|hh3
     ·exact FQ.f6 frk1 1 ⟨hh2,hh3,u16.1,u17,u24.1,u27.2,u8,trivial⟩
     ·rcases u13 with u13|u13
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge K (42) with hh6|hh6
        ·exact FQ.f7 frk2 3 ⟨hh3,hh5,hh6,u16.1,u17,u18,u2,u27.1,trivial⟩
        ·rcases lt_or_ge ((r-e)/2) (23) with hh7|hh7
         ·exact FQ.f12 frk8 1 ⟨bad,hh6,hh7,u0,u11,u13,u14.2,u16.2,u19,u24.1,u27.2,u28,u5,trivial⟩
         ·rcases u21 with u21|u21
          ·exact FQ.f11 frk6 12 ⟨bad,hh7,u11,u13,u14.1,u16.2,u18,u19,u21.2,u27.1,u4,trivial⟩
          ·exact FQ.f11 frk6 13 ⟨bad,u10,u16.1,u19,u21.1,u21.2.2,u22,u24.1,u25,u27.1,u4,u8,trivial⟩
       ·rcases u21 with u21|u21
        ·exact FQ.f9 frk4 1 ⟨bad,hh2,hh3,hh5,u11,u13,u16.2,u19,u21.2,u22,trivial⟩
        ·exact FQ.f11 frk6 14 ⟨bad,u10,u16.1,u19,u21.1,u21.2.2,u22,u24.1,u25,u27.1,u4,u8,trivial⟩
      ·rcases lt_or_ge K (44) with hh5|hh5
       ·exact FQ.f6 frk1 2 ⟨hh5,u13.1,u13.2.1,u16.1,u17,u24.1,u27.1,trivial⟩
       ·rcases u21 with u21|u21
        ·exact FQ.f11 frk6 15 ⟨bad,hh5,u0,u11,u13.2.2.1,u16.2,u19,u21.2,u24.1,u27.2,u28,u4,trivial⟩
        ·exact FQ.f11 frk6 16 ⟨bad,u13.1,u13.2.1,u16.1,u19,u21.1,u21.2.2,u22,u24.1,u25,u27.1,u4,trivial⟩
   ·exact FQ.f11 frk6 17 ⟨bad,hh0,u11,u16.2,u19,u22,u24.1,u25,u27,u4,u8,trivial⟩
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((16)*K+(95)*r+(-19)*e+(-66)*G+(16)*i+(-135)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (43) with hh0|hh0
  ·exact FQ.f7 frk2 4 ⟨hh0,u1,u16.1,u17,u2,u24.1,u25,u8,trivial⟩
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·exact FQ.f2 frk0 2 ⟨u21.2,u27,trivial⟩
    ·exact FQ.f11 frk6 18 ⟨bad,u1,u16.1,u18,u19,u21.1,u21.2.2,u24.1,u25,u26,u5,u8,trivial⟩
   ·exact FQ.f11 frk6 19 ⟨bad,u1,u11,u16.1,u17,u18,u19,u24.1,u27,u28,u5,u8,trivial⟩
   ·exact FQ.f10 frk5 4 ⟨bad,hh0,u1,u11,u18,u24.1,u27.2.1,u27.2.2,u28,u3,u5,trivial⟩
   ·rcases lt_or_ge r (45) with hh2|hh2
    ·exact FQ.f8 frk3 2 ⟨hh2,u1,u16.1,u17,u18,u2,u24.1,u27.2,u8,trivial⟩
    ·rcases u13 with u13|u13
     ·rcases u21 with u21|u21
      ·rcases lt_or_ge K (41) with hh5|hh5
       ·exact FQ.f10 frk5 5 ⟨bad,hh2,hh5,u1,u11,u17,u18,u19,u2,u27.1,u5,trivial⟩
       ·rcases lt_or_ge K (42) with hh7|hh7
        ·rcases lt_or_ge i (1) with hh8|hh8
         ·exact FQ.f10 frk5 6 ⟨bad,hh2,hh7,hh8,u11,u17,u18,u19,u2,u27.1,u5,trivial⟩
         ·exact FQ.f9 frk4 2 ⟨bad,hh2,hh5,hh8,u11,u13,u16.2,u19,u21.2,u5,trivial⟩
        ·exact FQ.f11 frk6 20 ⟨bad,hh7,u0,u11,u13,u16.2,u19,u21.2,u24.1,u27.2,u28,u5,trivial⟩
      ·exact FQ.f11 frk6 21 ⟨bad,u1,u16.1,u19,u21.1,u21.2.2,u24.1,u25,u26,u27.1,u5,u8,trivial⟩
     ·exact FQ.f11 frk6 22 ⟨bad,u11,u13.1,u16.2,u17,u18,u19,u24.1,u27.2,u28,u3,u5,trivial⟩
   ·exact FQ.f11 frk6 23 ⟨bad,hh0,u1,u11,u16.2,u19,u24.1,u25,u27,u28,u5,u8,trivial⟩
 ·have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((3)*K+(18)*r+(-20)*e+(-12)*G+(3)*i+(-42)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·exact FQ.f2 frk0 3 ⟨u21.2,u27,trivial⟩
   ·exact FQ.f11 frk6 24 ⟨bad,u16.1,u18,u19,u21.1,u21.2.2,u24.1,u25,u28,u3,u5,trivial⟩
  ·exact FQ.f11 frk6 25 ⟨bad,u11,u16.1,u17,u18,u19,u24.1,u27,u28,u3,u5,trivial⟩
  ·exact FQ.f11 frk6 26 ⟨bad,u11,u16.1,u17,u18,u24.1,u27.2.1,u27.2.2,u28,u3,u5,trivial⟩
  ·exact FQ.f11 frk6 27 ⟨bad,u11,u16.1,u17,u18,u19,u24.1,u27.2,u28,u3,u5,trivial⟩
  ·exact FQ.f11 frk6 28 ⟨bad,u11,u16.1,u17,u19,u24.1,u25,u27,u28,u3,u5,trivial⟩
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-128 ∧ 0≤-(H-128) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u23 : 0≤w-r-1 := by clear * - hwr;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((25)*K+(156)*r+(43)*e+(-108)*G+(151)*i+(-220)*v+(66)*c+(18)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·exact FQ.f2 frk0 4 ⟨u21.2,u27,trivial⟩
   ·exact FQ.f11 frk6 29 ⟨bad,u0,u16.1,u18,u19,u21.1,u21.2.2,u24.1,u25,u26,u4,u8,trivial⟩
  ·exact FQ.f11 frk6 30 ⟨bad,u11,u16.1,u17,u18,u19,u23,u24.1,u27,u28,u4,u8,trivial⟩
  ·exact FQ.f11 frk6 31 ⟨bad,u0,u11,u16.1,u17,u18,u24.1,u27.2.1,u27.2.2,u28,u4,u8,trivial⟩
  ·rcases lt_or_ge r (90) with hh1|hh1
   ·exact FQ.f11 frk6 32 ⟨bad,hh1,u11,u16.1,u17,u18,u19,u2,u22,u24.1,u27.2,u8,trivial⟩
   ·rcases lt_or_ge K (84) with hh2|hh2
    ·exact FQ.f11 frk6 33 ⟨bad,hh1,hh2,u11,u16.2,u18,u19,u2,u22,u24.1,u27.1,u8,trivial⟩
    ·rcases lt_or_ge r (91) with hh3|hh3
     ·exact FQ.f11 frk6 34 ⟨bad,hh2,hh3,u0,u11,u16.1,u17,u19,u24.1,u27.2,u28,u4,trivial⟩
     ·rcases lt_or_ge a (2) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (46) with hh5|hh5
       ·exact FQ.f12 frk8 2 ⟨bad,hh3,hh5,u0,u11,u14.2,u16.2,u18,u19,u24.1,u27.2,u28,u8,trivial⟩
       ·rcases u21 with u21|u21
        ·exact FQ.f12 frk8 3 ⟨bad,hh4,hh5,u0,u11,u14.1,u16.2,u19,u21.2,u24.2,u27.1,u3,u4,trivial⟩
        ·exact FQ.f11 frk6 35 ⟨bad,u0,u16.1,u18,u19,u21.1,u21.2.2,u24.1,u25,u27.2,u4,u8,trivial⟩
      ·exact FQ.f11 frk7 0 ⟨bad,hh4,u0,u11,u16.2,u17,u18,u19,u24.1,u27.2,u3,u4,trivial⟩
  ·exact FQ.f11 frk7 1 ⟨bad,u0,u11,u16.1,u17,u19,u24.1,u25,u26,u27,u4,u8,trivial⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u16 : 0≤H-128 ∧ 0≤-(H-128) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u23 : 0≤w-r-1 := by clear * - hwr;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((15)*K+(97)*r+(-108)*e+(-66)*G+(101)*i+(-136)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·exact FQ.f2 frk0 5 ⟨u21.2,u27,trivial⟩
   ·exact FQ.f11 frk7 2 ⟨bad,u0,u16.1,u18,u19,u21.1,u21.2.2,u24.1,u25,u26,u28,u5,trivial⟩
  ·exact FQ.f11 frk7 3 ⟨bad,u11,u16.1,u17,u18,u19,u23,u24.1,u27,u28,u5,u8,trivial⟩
  ·exact FQ.f11 frk7 4 ⟨bad,u0,u11,u16.1,u17,u18,u24.1,u27.2.1,u27.2.2,u28,u5,u8,trivial⟩
  ·rcases lt_or_ge r (90) with hh1|hh1
   ·exact FQ.f11 frk7 5 ⟨bad,hh1,u11,u16.1,u17,u18,u19,u24.1,u27.2,u28,u5,u8,trivial⟩
   ·rcases u13 with u13|u13
    ·rcases u21 with u21|u21
     ·exact FQ.f10 frk5 7 ⟨bad,hh1,u0,u11,u13,u16.2,u18,u19,u21.2,u27.1,u5,trivial⟩
     ·exact FQ.f11 frk7 6 ⟨bad,u0,u16.1,u18,u19,u21.1,u21.2.2,u24.1,u26,u27.2,u28,u5,trivial⟩
    ·exact FQ.f11 frk7 7 ⟨bad,u0,u11,u13.2.1,u16.1,u17,u18,u19,u24.1,u27.2,u28,u5,trivial⟩
  ·exact FQ.f11 frk7 8 ⟨bad,u0,u11,u16.1,u17,u19,u24.1,u25,u26,u27,u28,u5,trivial⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-256 ∧ 0≤-(H-256) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u23 : 0≤w-r-1 := by clear * - hwr;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((15)*K+(96)*r+(-60)*e+(-66)*G+(98)*i+(-134)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (171) with hh0|hh0
  ·exact FQ.f7 frk2 5 ⟨hh0,u1,u16.1,u17,u2,u24.1,u25,u8,trivial⟩
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·exact FQ.f2 frk0 6 ⟨u21.2,u27,trivial⟩
    ·exact FQ.f11 frk7 9 ⟨bad,u0,u16.1,u18,u19,u21.1,u21.2.2,u24.1,u25,u26,u28,u5,trivial⟩
   ·exact FQ.f11 frk7 10 ⟨bad,u11,u16.1,u17,u18,u19,u23,u24.1,u27,u28,u5,u8,trivial⟩
   ·exact FQ.f11 frk7 11 ⟨bad,u0,u11,u16.1,u17,u18,u24.1,u27.2.1,u27.2.2,u28,u5,u8,trivial⟩
   ·rcases lt_or_ge w (333) with hh2|hh2
    ·exact FQ.f11 frk7 12 ⟨bad,hh2,u0,u11,u16.1,u17,u19,u24.1,u27.1,u28,u3,u5,trivial⟩
    ·rcases u21 with u21|u21
     ·rcases lt_or_ge r (179) with hh5|hh5
      ·exact FQ.f8 frk3 3 ⟨hh5,u1,u16.1,u17,u18,u2,u24.1,u27.2,u8,trivial⟩
      ·rcases lt_or_ge K (166) with hh6|hh6
       ·exact FQ.f7 frk2 6 ⟨hh5,hh6,u1,u16.1,u17,u18,u2,u27.1,trivial⟩
       ·rcases lt_or_ge i (1) with hh7|hh7
        ·rcases lt_or_ge ((r-e)/2) (90) with hh8|hh8
         ·exact FQ.f9 frk4 3 ⟨hh2,hh7,hh8,u14.2,u16.2,u18,u2,u21.2,u27.2,u5,trivial⟩
         ·exact FQ.f11 frk7 13 ⟨bad,hh2,hh7,hh8,u11,u14.1,u16.2,u18,u19,u21.2,u27.2,u5,trivial⟩
        ·exact FQ.f11 frk7 14 ⟨bad,hh6,hh7,u11,u16.2,u19,u21.2,u24.1,u27.2,u28,u3,u5,trivial⟩
     ·exact FQ.f11 frk7 15 ⟨bad,u0,u16.1,u18,u19,u21.1,u21.2.2,u24.1,u25,u26,u28,u5,trivial⟩
   ·exact FQ.f11 frk7 16 ⟨bad,hh0,u0,u11,u17,u19,u24.1,u25,u26,u27,u28,u5,trivial⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-512 ∧ 0≤-(H-512) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((52)*K+(342)*r+(-318)*e+(-234)*G+(52)*i+(-477)*v+(142)*c+(39)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·exact FQ.f2 frk0 7 ⟨u21.2,u27,trivial⟩
   ·exact FQ.f11 frk7 17 ⟨bad,u1,u16.1,u18,u19,u21.1,u21.2.2,u24.1,u25,u26,u5,u8,trivial⟩
  ·exact FQ.f11 frk7 18 ⟨bad,u1,u11,u16.1,u17,u18,u19,u24.1,u27,u3,u5,u8,trivial⟩
  ·exact FQ.f11 frk7 19 ⟨bad,u1,u11,u16.1,u17,u18,u24.1,u27.2.1,u27.2.2,u28,u5,u8,trivial⟩
  ·rcases lt_or_ge e (1) with hh1|hh1
   ·exact FQ.f11 frk7 20 ⟨bad,hh1,u11,u16.1,u17,u18,u19,u22,u24.1,u27.2,u28,u8,trivial⟩
   ·rcases lt_or_ge K (332) with hh2|hh2
    ·exact FQ.f8 frk3 4 ⟨hh2,u1,u16.1,u17,u18,u2,u24.1,u27.1,u8,trivial⟩
    ·rcases lt_or_ge ((r-e)/2) (179) with hh3|hh3
     ·exact FQ.f8 frk3 5 ⟨hh2,hh3,u14.2,u16.1,u17,u24.1,u27.2,u5,u8,trivial⟩
     ·rcases u21 with u21|u21
      ·rcases u13 with u13|u13
       ·exact FQ.f11 frk7 21 ⟨bad,hh1,hh3,u11,u13,u14.1,u16.2,u18,u19,u21.2,u27.1,trivial⟩
       ·rcases lt_or_ge ((r-e)/2) (180) with hh6|hh6
        ·exact FQ.f8 frk3 6 ⟨hh6,u13.1,u13.2.1,u14.2,u16.1,u17,u24.1,u27.2,u5,trivial⟩
        ·exact FQ.f12 frk8 4 ⟨bad,hh1,hh6,u0,u11,u13.2.2.1,u14.1,u16.2,u19,u21.2,u24.2,u27.1,u28,trivial⟩
      ·exact FQ.f11 frk7 22 ⟨bad,u1,u16.1,u19,u21.1,u21.2.2,u24.1,u25,u26,u27.1,u5,u8,trivial⟩
  ·exact FQ.f11 frk7 23 ⟨bad,u1,u11,u16.1,u17,u19,u24.1,u25,u26,u27,u5,u8,trivial⟩
 ·have u1 : 0≤1-i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-1024 := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((11)*K+(70)*r+(-81)*e+(-48)*G+(11)*i+(-98)*v+(30)*c+(8)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·exact FQ.f2 frk0 8 ⟨u21.2,u27,trivial⟩
   ·exact FQ.f11 frk7 24 ⟨bad,u1,u16,u18,u19,u21.1,u21.2.2,u24.1,u25,u26,u5,u8,trivial⟩
  ·exact FQ.f11 frk7 25 ⟨bad,u1,u11,u16,u17,u18,u19,u24.1,u27,u3,u5,u8,trivial⟩
  ·exact FQ.f11 frk7 26 ⟨bad,u1,u11,u16,u17,u18,u24.1,u27.2.1,u27.2.2,u3,u5,u8,trivial⟩
  ·exact FQ.f11 frk7 27 ⟨bad,u1,u11,u16,u17,u18,u19,u24.1,u27.2,u28,u5,u8,trivial⟩
  ·exact FQ.f11 frk7 28 ⟨bad,u1,u11,u16,u17,u19,u24.1,u25,u26,u27,u5,u8,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
