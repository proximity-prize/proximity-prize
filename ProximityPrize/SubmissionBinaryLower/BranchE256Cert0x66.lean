import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 209198476 (.sub (.v 0) (.v 1))) (.mul 134746785 (.v 1))) (.mul (-249929761) (.v 2))) (.mul 83484739 (.v 3))) (.mul 62609566 (.sub (.v 4) (.v 5)))) (.mul (-135876713) (.v 6))) (.mul (-83455838) (.sub (.v 7) (.v 5)))) (.mul 7869063 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 20817971 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr7:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr13:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr16:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr17:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr18:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr19:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr20:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr21:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr22:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fr23:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr24:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr25:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def fr26:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def fr27:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 0))
private noncomputable def fr28:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def fr29:FQ.R:=.le (.v 1) (.k 2)
private noncomputable def fr30:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.add (.v 0) (.v 3)) (.v 2))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr32:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr33:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 4)
private noncomputable def fr34:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr35:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr36:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr37:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr38:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr39:FQ.R:=.le (.k 256) (.v 12)
private noncomputable def fr40:FQ.R:=.le (.v 12) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr42:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 12))
private noncomputable def fr43:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 209198476 (.sub (.v 0) (.v 1))) (.mul 134746785 (.v 1))) (.mul (-249929761) (.v 2))) (.mul 83484739 (.v 3))) (.mul 62609566 (.sub (.v 4) (.v 5)))) (.mul (-135876713) (.v 6))) (.mul (-83455838) (.sub (.v 7) (.v 5)))) (.mul 7869063 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 20817971 (.v 11))) (.mul 106042699 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 13))) (.k 0)
private noncomputable def fr44:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr45:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr46:FQ.R:=.le (.v 12) (.v 13)
private noncomputable def fr47:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) (-1))
private noncomputable def fr48:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr49:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr50:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr51:FQ.R:=.le (.mulr (.v 12) 0) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr52:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr53:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 0)
private noncomputable def fr54:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr55:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 7)
private noncomputable def fr56:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr57:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr58:FQ.R:=.le (.mulr (.v 12) 1) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr60:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr61:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 13)) (.v 8)) (.v 4))
private noncomputable def fr62:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 2)
private noncomputable def fr63:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6)) (.mul 2 (.k 51))
private noncomputable def fr64:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr65:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr66:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr67:FQ.R:=.le (.k 256) (.v 8)
private noncomputable def fr68:FQ.R:=.le (.v 8) (.v 9)
private noncomputable def fr69:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr70:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 7)) (.v 4))
private noncomputable def fr71:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 9))) (.v 5)) (.mul 2 (.k 51))
private noncomputable def fr72:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr73:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 38))
private noncomputable def fr74:FQ.R:=.le (.sub (.v 13) (.v 12)) (.v 11)
private noncomputable def fr75:FQ.R:=.le (.mul 4 (.add (.k 38) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr76:FQ.R:=.le (.v 12) (.mul 16 (.k 16))
private noncomputable def fr77:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr78:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mulr (.v 8) 2)
private noncomputable def fr79:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 8)
private noncomputable def fr80:FQ.R:=.le (.mul 2 (.add (.k 51) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6))
private noncomputable def fr81:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 39))
private noncomputable def fr82:FQ.R:=.le (.mul 4 (.add (.k 39) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr83:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 12)
private noncomputable def fr84:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 27))
private noncomputable def fr85:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr86:FQ.R:=.le (.v 12) (.mul 16 (.k 17))
private noncomputable def fr87:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 7)) (.mul 2 (.v 5)))
private noncomputable def fr88:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 42))
private noncomputable def fr89:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 8)
private noncomputable def fr90:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mulr (.v 5) 2)
private noncomputable def fr91:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def fr92:FQ.R:=.le (.mul 4 (.add (.k 42) (.k 1))) (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def fr93:FQ.R:=.le (.v 5) (.mul 16 (.k 17))
private noncomputable def fr94:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 12)
private noncomputable def fr95:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr96:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr97:FQ.R:=.le (.mulr (.v 12) 3) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr98:FQ.R:=.eq (.v 13) (.v 12)
private noncomputable def fr99:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr100:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr101:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr103:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def fr104:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def fr105:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr106:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr107:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr108:FQ.R:=.le (.v 4) (.k 342)
private noncomputable def fr109:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr110:FQ.R:=.eq (.v 7) (.v 6)
private noncomputable def fr111:FQ.R:=.le (.sub (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7))) (.v 3)) (.mul 2 (.k 2))
private noncomputable def fr112:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr113:FQ.R:=.le (.add (.k 342) (.k 1)) (.v 4)
private noncomputable def fr114:FQ.R:=.le (.v 6) (.mul 16 (.k 16))
private noncomputable def fr115:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr116:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr117:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr118:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def fr119:FQ.R:=.le (.mulr (.v 7) 3) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr120:FQ.R:=.eq (.v 8) (.v 7)
private noncomputable def fr121:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 6)) (.k 0)
private noncomputable def fr122:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 7)
private noncomputable def fr123:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 57))
private noncomputable def fr124:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6)) (.mul 2 (.k 2))
private noncomputable def fr125:FQ.R:=.le (.mul 4 (.add (.k 57) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr126:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr127:FQ.R:=.le (.sub (.sub (.v 3) (.v 8)) (.v 4)) (.mul 2 (.neg (.k 48)))
private noncomputable def fr128:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 61))
private noncomputable def fr129:FQ.R:=.le (.sub (.sub (.v 2) (.v 7)) (.v 3)) (.mul 2 (.neg (.k 48)))
private noncomputable def fr130:FQ.R:=.le (.v 6) (.mul 16 (.k 18))
private noncomputable def fr131:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 35 (.v 4))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr132:FQ.R:=.le (.sub (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8))) (.v 4)) (.mul 2 (.k 2))
private noncomputable def fr133:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 7)
private noncomputable def fr134:FQ.R:=.le (.v 9) (.k 1988)
private noncomputable def fr135:FQ.R:=.le (.v 2) (.k 253)
private noncomputable def fr136:FQ.R:=.le (.add (.k 253) (.k 1)) (.v 3)
private noncomputable def fr137:FQ.R:=.le (.v 12) (.mul 16 (.k 19))
private noncomputable def fr138:FQ.R:=.le (.sub (.sub (.v 2) (.v 7)) (.v 3)) (.mul 2 (.neg (.k 53)))
private noncomputable def fr139:FQ.R:=.le (.v 6) (.mul 16 (.k 20))
private noncomputable def fr140:FQ.R:=.le (.sub (.sub (.v 3) (.v 8)) (.v 4)) (.mul 2 (.neg (.k 56)))
private noncomputable def fr141:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 71))
private noncomputable def fr142:FQ.R:=.le (.sub (.sub (.v 2) (.v 7)) (.v 3)) (.mul 2 (.neg (.k 56)))
private noncomputable def fr143:FQ.R:=.le (.v 6) (.mul 16 (.k 21))
private noncomputable def fr144:FQ.R:=.le (.mul 16 (.add (.k 21) (.k 1))) (.v 7)
private noncomputable def fr145:FQ.R:=.le (.v 2) (.k 293)
private noncomputable def fr146:FQ.R:=.le (.add (.k 293) (.k 1)) (.v 3)
private noncomputable def fr147:FQ.R:=.le (.v 12) (.mul 16 (.k 22))
private noncomputable def fr148:FQ.R:=.le (.mul 16 (.add (.k 22) (.k 1))) (.v 7)
private noncomputable def fr149:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 77))
private noncomputable def fr150:FQ.R:=.le (.mul 4 (.add (.k 77) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr151:FQ.R:=.le (.v 12) (.mul 16 (.k 23))
private noncomputable def fr152:FQ.R:=.le (.sub (.sub (.v 3) (.v 8)) (.v 4)) (.mul 2 (.neg (.k 64)))
private noncomputable def fr153:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 81))
private noncomputable def fr154:FQ.R:=.le (.sub (.sub (.v 2) (.v 7)) (.v 3)) (.mul 2 (.neg (.k 64)))
private noncomputable def fr155:FQ.R:=.le (.v 6) (.mul 16 (.k 24))
private noncomputable def fr156:FQ.R:=.le (.mul 16 (.add (.k 24) (.k 1))) (.v 7)
private noncomputable def fr157:FQ.R:=.le (.v 9) (.k 2628)
private noncomputable def fr158:FQ.R:=.le (.v 2) (.k 333)
private noncomputable def fr159:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 3)
private noncomputable def fr160:FQ.R:=.le (.v 12) (.mul 16 (.k 25))
private noncomputable def fr161:FQ.R:=.le (.mul 16 (.add (.k 25) (.k 1))) (.v 12)
private noncomputable def fr162:FQ.R:=.le (.v 2) (.v 3)
private noncomputable def fr163:FQ.R:=.le (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 3))) (.v 1)) (.mul 2 (.k 2))
private noncomputable def fr164:FQ.R:=.le (.mul 16 (.add (.k 23) (.k 1))) (.v 2)
private noncomputable def fr165:FQ.R:=.le (.mul 2 (.add (.neg (.k 64)) (.k 1))) (.sub (.sub (.v 0) (.v 3)) (.v 1))
private noncomputable def fr166:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 2)
private noncomputable def fr167:FQ.R:=.le (.mul 2 (.add (.neg (.k 56)) (.k 1))) (.sub (.sub (.v 0) (.v 3)) (.v 1))
private noncomputable def fr168:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 2)
private noncomputable def fr169:FQ.R:=.le (.mul 2 (.add (.neg (.k 53)) (.k 1))) (.sub (.sub (.v 0) (.v 3)) (.v 1))
private noncomputable def fr170:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 2)
private noncomputable def fr171:FQ.R:=.le (.mul 2 (.add (.neg (.k 48)) (.k 1))) (.sub (.sub (.v 0) (.v 3)) (.v 1))
private noncomputable def fr172:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def fr173:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr174:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 54))
private noncomputable def fr175:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr176:FQ.R:=.le (.mul 4 (.add (.k 54) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr177:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 4)))
private noncomputable def fr178:FQ.R:=.le (.v 5) (.v 6)
private noncomputable def fr179:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 6)) (.v 3)) (.v 0))
private noncomputable def fr180:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr181:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def fr182:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr183:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 5)
private noncomputable def fr184:FQ.R:=.le (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1))) (.mul 4 (.k 45))
private noncomputable def fr185:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr186:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr187:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr188:FQ.R:=.le (.v 4) (.k 364)
private noncomputable def fr189:FQ.R:=.le (.mul 4 (.add (.k 45) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def fr190:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def fr191:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 8)) (.v 5)) (.v 2))
private noncomputable def fr192:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 8)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr193:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 1))
private noncomputable def fr194:FQ.R:=.le (.add (.k 364) (.k 1)) (.v 4)
private noncomputable def fr195:FQ.R:=.le (.v 7) (.mul 16 (.k 17))
private noncomputable def fr196:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 7)
private noncomputable def fr197:FQ.R:=.le (.v 2) (.k 239)
private noncomputable def fr198:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6)) (.mul 2 (.k 1))
private noncomputable def fr199:FQ.R:=.le (.add (.k 239) (.k 1)) (.v 3)
private noncomputable def fr200:FQ.R:=.le (.v 12) (.mul 16 (.k 18))
private noncomputable def fr201:FQ.R:=.le (.sub (.sub (.v 2) (.v 7)) (.v 3)) (.mul 2 (.neg (.k 51)))
private noncomputable def fr202:FQ.R:=.le (.v 6) (.mul 16 (.k 19))
private noncomputable def fr203:FQ.R:=.le (.v 4) (.v 5)
private noncomputable def fr204:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def fr205:FQ.R:=.le (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 5))) (.v 1)) (.mul 2 (.k 1))
private noncomputable def fr206:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 4)
private noncomputable def fr207:FQ.R:=.le (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1))) (.mul 4 (.k 53))
private noncomputable def fr208:FQ.R:=.le (.mul 4 (.add (.k 53) (.k 1))) (.add (.sub (.sub (.v 5) (.v 3)) (.v 6)) (.mul 2 (.v 4)))
private noncomputable def fr209:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 68))
private noncomputable def fr210:FQ.R:=.le (.mul 4 (.add (.k 53) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def fr211:FQ.R:=.le (.sub (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8))) (.v 4)) (.mul 2 (.k 1))
private noncomputable def fr212:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 7)
private noncomputable def fr213:FQ.R:=.le (.v 9) (.k 2187)
private noncomputable def fr214:FQ.R:=.le (.v 2) (.k 279)
private noncomputable def fr215:FQ.R:=.le (.add (.k 279) (.k 1)) (.v 3)
private noncomputable def fr216:FQ.R:=.le (.v 12) (.mul 16 (.k 21))
private noncomputable def fr217:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 74))
private noncomputable def fr218:FQ.R:=.le (.mul 4 (.add (.k 74) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr219:FQ.R:=.le (.mul 16 (.add (.k 22) (.k 1))) (.v 4)
private noncomputable def fr220:FQ.R:=.le (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1))) (.mul 4 (.k 61))
private noncomputable def fr221:FQ.R:=.le (.mul 4 (.add (.k 61) (.k 1))) (.add (.sub (.sub (.v 5) (.v 3)) (.v 6)) (.mul 2 (.v 4)))
private noncomputable def fr222:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 78))
private noncomputable def fr223:FQ.R:=.le (.mul 4 (.add (.k 61) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def fr224:FQ.R:=.le (.v 6) (.mul 16 (.k 23))
private noncomputable def fr225:FQ.R:=.le (.mul 16 (.add (.k 23) (.k 1))) (.v 7)
private noncomputable def fr226:FQ.R:=.le (.v 9) (.k 2507)
private noncomputable def fr227:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr228:FQ.R:=.le (.mul 16 (.add (.k 23) (.k 1))) (.v 6)
private noncomputable def fr229:FQ.R:=.le (.v 4) (.k 513)
private noncomputable def fr230:FQ.R:=.le (.sub (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7))) (.v 3)) (.mul 2 (.k 1))
private noncomputable def fr231:FQ.R:=.le (.add (.k 513) (.k 1)) (.v 4)
private noncomputable def fr232:FQ.R:=.le (.mul 16 (.add (.k 24) (.k 1))) (.v 12)
private noncomputable def fr233:FQ.R:=.le (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 3))) (.v 1)) (.mul 2 (.k 1))
private noncomputable def fr234:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 2)
private noncomputable def fr235:FQ.R:=.le (.mul 2 (.add (.neg (.k 51)) (.k 1))) (.sub (.sub (.v 0) (.v 3)) (.v 1))
private noncomputable def fr236:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 5))) (.v 1))
private noncomputable def fr237:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 5))) (.v 1))
private noncomputable def fr238:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 41))
private noncomputable def fr239:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr240:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr241:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr242:FQ.R:=.le (.mul 4 (.add (.k 41) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def fr243:FQ.R:=.le (.v 7) (.mul 16 (.k 16))
private noncomputable def fr244:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 42))
private noncomputable def fr245:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr246:FQ.R:=.le (.mul 4 (.add (.k 42) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def fr247:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr248:FQ.R:=.le (.sub (.sub (.v 4) (.v 13)) (.v 6)) (.mul 2 (.neg (.k 45)))
private noncomputable def fr249:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 58))
private noncomputable def fr250:FQ.R:=.le (.mul 4 (.add (.k 58) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr251:FQ.R:=.le (.mul 2 (.add (.neg (.k 45)) (.k 1))) (.sub (.sub (.v 4) (.v 13)) (.v 6))
private noncomputable def fr252:FQ.R:=.eq (.v 13) (.mul 2 (.v 12))
private noncomputable def fr253:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def fr254:FQ.R:=.eq (.v 13) (.mul 3 (.v 12))
private noncomputable def fr255:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr256:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr257:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 7)
private noncomputable def fr258:FQ.R:=.le (.mulr (.v 12) 8) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr259:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr260:FQ.R:=.le (.mul 4 (.v 12)) (.v 11)
private noncomputable def fr261:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr262:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 25))
private noncomputable def fr263:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 4)) (.v 1))
private noncomputable def fr264:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr265:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr266:FQ.R:=.le (.mul 4 (.add (.k 25) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def fr267:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 40))
private noncomputable def fr268:FQ.R:=.le (.mul 4 (.add (.k 40) (.k 1))) (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def fr269:FQ.R:=.le (.v 5) (.mul 16 (.k 16))
private noncomputable def fr270:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 500000450 (.sub (.v 0) (.v 1))) (.mul 405834477 (.v 1))) (.mul (-499999900) (.v 2))) (.mul 209798571 (.v 3))) (.mul 158458578 (.sub (.v 4) (.v 5)))) (.mul (-293101492) (.v 6))) (.mul (-209813294) (.sub (.v 7) (.v 5)))) (.mul 6888769 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 51471560 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr271:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr272:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr273:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 500000450 (.sub (.v 0) (.v 1))) (.mul 405834477 (.v 1))) (.mul (-499999900) (.v 2))) (.mul 209798571 (.v 3))) (.mul 158458578 (.sub (.v 4) (.v 5)))) (.mul (-293101492) (.v 6))) (.mul (-209813294) (.sub (.v 7) (.v 5)))) (.mul 6888769 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 51471560 (.v 11))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 107687 (.v 13))) (.k 0)
private noncomputable def fr274:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr275:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr276:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr277:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr278:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr279:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 2)
private noncomputable def fr280:FQ.R:=.le (.sub (.add (.v 0) (.v 2)) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr281:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr282:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr283:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr284:FQ.R:=.le (.v 5) (.v 4)
private noncomputable def fr285:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr286:FQ.R:=.le (.mulr (.v 7) 0) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr287:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr288:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 38))
private noncomputable def fr289:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr290:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr291:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fr292:FQ.R:=.le (.mul 4 (.add (.k 42) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr293:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 55))
private noncomputable def fr294:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr295:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr296:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def fr297:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr298:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 54))
private noncomputable def fr299:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def fr300:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr301:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr302:FQ.R:=.le (.mulr (.v 8) 3) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr303:FQ.R:=.eq (.v 9) (.v 8)
private noncomputable def fr304:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def fr305:FQ.R:=.le (.mul 4 (.add (.k 42) (.k 1))) (.add (.sub (.sub (.v 5) (.v 3)) (.v 6)) (.mul 2 (.v 4)))
private noncomputable def fr306:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 55))
private noncomputable def fr307:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr308:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 5))
private noncomputable def fr309:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 7)) (.v 0))
private noncomputable def fr310:FQ.R:=.eq (.v 9) (.mul 3 (.v 8))
private noncomputable def fr311:FQ.R:=.le (.mulr (.v 8) 8) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr312:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr313:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 128))
private noncomputable def fr314:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 11))
private noncomputable def fr315:FQ.R:=.le (.mul 4 (.add (.k 128) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr316:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 136))
private noncomputable def fr317:FQ.R:=.le (.mul 4 (.add (.k 136) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr318:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 144))
private noncomputable def fr319:FQ.R:=.le (.mul 4 (.add (.k 144) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr320:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 8)
private noncomputable def fr321:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 152))
private noncomputable def fr322:FQ.R:=.le (.mul 4 (.add (.k 152) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr323:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 8)
private noncomputable def fr324:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 160))
private noncomputable def fr325:FQ.R:=.le (.mul 4 (.add (.k 160) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr326:FQ.R:=.le (.v 12) (.mul 16 (.k 20))
private noncomputable def fr327:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 12)
private noncomputable def fr328:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr329:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6))
private noncomputable def fr330:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr331:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr332:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 3) (.v 0))) (.v 2))
private noncomputable def fr333:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr334:FQ.R:=.le (.sub (.sub (.mul 3 (.v 1)) (.mul 2 (.v 4))) (.v 2)) (.mul 2 (.k 1))
private noncomputable def fr335:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr336:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 8)
private noncomputable def fr337:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6))
private noncomputable def fr338:FQ.R:=.le (.mulr (.v 12) 9) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr64,fr289],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr330,fr289,fr331],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr277,fr278,fr279,fr280],[2,1,3,2]⟩,⟨[fr23,fr272,fr328,fr72],[3,1,1,2]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr24,fr28,fr29,fr30],[1,1,1,1]⟩,⟨[fr14,fr162,fr163,fr164,fr165],[2,1,1,1,3]⟩,⟨[fr14,fr162,fr163,fr166,fr167],[2,1,1,1,3]⟩,⟨[fr14,fr162,fr163,fr168,fr169],[2,1,1,1,3]⟩,⟨[fr14,fr162,fr163,fr170,fr171],[2,1,1,1,3]⟩,⟨[fr162,fr182,fr233,fr234,fr235],[1,2,1,1,3]⟩,⟨[fr245,fr3,fr54,fr297,fr182],[3,2,1,1,2]⟩]
private theorem frk3:FQ.allOk 4 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr23,fr24,fr25,fr26,fr27],[1,1,2,1,1]⟩,⟨[fr2,fr14,fr282,fr173,fr64,fr112],[4,1,1,1,3,2]⟩,⟨[fr23,fr332,fr333,fr334,fr64],[1,1,3,2,3]⟩]
private theorem frk4:FQ.allOk 5 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr23,fr90,fr91,fr92,fr93],[8,1,2,2,2]⟩,⟨[fr203,fr204,fr182,fr205,fr206,fr207],[2,(-3),4,2,2,3]⟩,⟨[fr203,fr204,fr182,fr205,fr219,fr220],[2,(-3),4,2,2,3]⟩,⟨[fr177,fr204,fr180,fr181,fr182,fr236],[2,1,1,2,2,1]⟩,⟨[fr14,fr177,fr204,fr180,fr181,fr237],[2,2,1,1,2,1]⟩,⟨[fr23,fr90,fr266,fr268,fr269],[8,1,2,2,2]⟩]
private theorem frk5:FQ.allOk 6 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr177,fr178,fr179,fr180,fr181,fr182,fr183,fr184],[4,2,(-1),2,4,8,2,3]⟩,⟨[fr14,fr185,fr105,fr186,fr187,fr107,fr188,fr189],[9,5,4,3,6,5,1,2]⟩,⟨[fr23,fr178,fr263,fr264,fr265,fr90,fr266,fr267],[2,2,(-1),(-6),2,1,3,2]⟩,⟨[fr14,fr105,fr186,fr187,fr77,fr107],[3,3,1,2,1,2]⟩]
private theorem frk6:FQ.allOk 7 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr102,fr14,fr103,fr104,fr105,fr106,fr107,fr108],[1,3,4,4,3,1,3,3]⟩,⟨[fr14,fr105,fr106,fr109,fr110,fr111,fr112,fr113,fr114],[3,3,1,3,4,1,3,3,4]⟩,⟨[fr14,fr105,fr106,fr109,fr110,fr107,fr112,fr129,fr130],[6,6,2,3,1,3,4,3,1]⟩,⟨[fr14,fr105,fr106,fr109,fr110,fr107,fr112,fr138,fr139],[6,6,2,3,1,3,4,3,1]⟩,⟨[fr14,fr105,fr106,fr109,fr110,fr107,fr112,fr142,fr143],[6,6,2,3,1,3,4,3,1]⟩,⟨[fr14,fr105,fr106,fr109,fr110,fr107,fr112,fr154,fr155],[6,6,2,3,1,3,4,3,1]⟩,⟨[fr14,fr185,fr105,fr106,fr109,fr110,fr107,fr201,fr202],[6,4,2,2,3,1,3,3,1]⟩,⟨[fr14,fr185,fr105,fr106,fr109,fr110,fr107,fr210,fr139],[12,8,4,4,9,2,6,3,2]⟩,⟨[fr14,fr185,fr105,fr106,fr109,fr110,fr107,fr223,fr224],[12,8,4,4,9,2,6,3,2]⟩,⟨[fr14,fr104,fr105,fr106,fr107,fr227,fr228,fr229],[3,4,3,1,3,1,4,3]⟩,⟨[fr14,fr185,fr106,fr109,fr110,fr230,fr231,fr155],[3,3,1,3,4,1,3,4]⟩,⟨[fr2,fr37,fr14,fr66,fr284,fr69,fr285,fr286],[14,4,2,2,2,2,6,1]⟩,⟨[fr245,fr106,fr294,fr272,fr110,fr295,fr296,fr246,fr114],[193,2,12,33,40,33,66,60,40]⟩]
private theorem frk7:FQ.allOk 8 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr115,fr14,fr116,fr117,fr118,fr119,fr120,fr121,fr122,fr123],[8,24,24,8,18,3,4,12,5,6]⟩,⟨[fr14,fr116,fr117,fr118,fr119,fr120,fr121,fr126,fr127,fr128],[18,18,6,11,1,3,9,4,5,2]⟩,⟨[fr14,fr116,fr117,fr118,fr119,fr120,fr126,fr133,fr135],[6,6,2,6,3,4,4,5,6]⟩,⟨[fr14,fr116,fr117,fr118,fr119,fr120,fr121,fr126,fr140,fr141],[18,18,6,11,1,3,9,4,5,2]⟩,⟨[fr14,fr116,fr117,fr118,fr119,fr120,fr126,fr144,fr145],[6,6,2,6,3,4,4,5,6]⟩,⟨[fr115,fr14,fr116,fr117,fr118,fr119,fr120,fr121,fr148,fr149],[8,24,24,8,18,3,4,12,5,6]⟩,⟨[fr14,fr116,fr117,fr118,fr119,fr120,fr121,fr126,fr152,fr153],[18,18,6,11,1,3,9,4,5,2]⟩,⟨[fr14,fr116,fr117,fr118,fr119,fr120,fr126,fr156,fr158],[6,6,2,6,3,4,4,5,6]⟩,⟨[fr14,fr172,fr116,fr117,fr118,fr119,fr120,fr121,fr173,fr174],[24,5,24,8,18,3,4,12,8,6]⟩,⟨[fr14,fr185,fr190,fr105,fr191,fr192,fr120,fr193,fr194,fr195],[5,3,4,2,4,1,12,4,9,12]⟩,⟨[fr14,fr185,fr116,fr117,fr118,fr119,fr120,fr196,fr197],[6,4,2,2,6,3,4,5,6]⟩,⟨[fr14,fr185,fr116,fr117,fr118,fr119,fr120,fr121,fr208,fr209],[36,8,28,12,27,2,6,18,5,4]⟩,⟨[fr14,fr185,fr116,fr117,fr118,fr119,fr120,fr212,fr214],[6,4,2,2,6,3,4,5,6]⟩,⟨[fr14,fr116,fr117,fr118,fr119,fr120,fr121,fr173,fr144,fr217],[24,24,8,18,3,4,12,8,5,6]⟩,⟨[fr14,fr185,fr116,fr117,fr118,fr119,fr120,fr121,fr221,fr222],[36,8,28,12,27,2,6,18,5,4]⟩,⟨[fr14,fr239,fr105,fr240,fr192,fr120,fr241,fr242,fr243,fr112],[33,33,33,1,6,20,33,30,20,80]⟩,⟨[fr245,fr14,fr185,fr239,fr240,fr192,fr120,fr241,fr243,fr246],[47,33,33,33,1,6,20,33,20,30]⟩,⟨[fr245,fr14,fr185,fr239,fr240,fr192,fr120,fr241,fr246,fr243],[47,33,33,33,1,6,20,33,30,20]⟩]
private theorem frk8:FQ.allOk 9 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr2,fr65,fr14,fr66,fr67,fr68,fr69,fr70,fr71,fr72,fr73],[23,9,3,3,4,4,11,(-3),1,2,6]⟩,⟨[fr77,fr2,fr37,fr65,fr14,fr66,fr68,fr70,fr78,fr71,fr79],[5,21,9,9,3,3,8,(-9),3,5,2]⟩,⟨[fr2,fr65,fr14,fr66,fr68,fr69,fr70,fr87,fr88,fr89],[14,6,2,2,2,6,(-1),1,4,2]⟩,⟨[fr14,fr116,fr117,fr118,fr119,fr120,fr131,fr132,fr126,fr133,fr134],[228,228,55,180,60,160,3,10,63,20,3]⟩,⟨[fr14,fr116,fr117,fr118,fr119,fr120,fr131,fr132,fr126,fr156,fr157],[228,228,55,180,60,160,3,10,63,20,3]⟩,⟨[fr14,fr185,fr116,fr117,fr118,fr119,fr120,fr131,fr211,fr212,fr213],[228,63,165,55,180,60,160,3,10,20,3]⟩,⟨[fr14,fr185,fr116,fr117,fr118,fr119,fr120,fr131,fr211,fr225,fr226],[228,63,165,55,180,60,160,3,10,20,3]⟩,⟨[fr14,fr185,fr299,fr116,fr300,fr301,fr302,fr303,fr304,fr305,fr306],[99,80,99,19,3,18,20,60,99,50,40]⟩,⟨[fr31,fr2,fr65,fr14,fr67,fr308,fr309,fr310,fr311,fr312,fr313],[5,29,45,36,108,3,18,(-12),9,43,54]⟩,⟨[fr31,fr2,fr65,fr14,fr308,fr309,fr310,fr311,fr312,fr79,fr316],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[fr31,fr2,fr65,fr14,fr308,fr309,fr310,fr311,fr312,fr89,fr318],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[fr31,fr2,fr65,fr14,fr308,fr309,fr310,fr311,fr312,fr320,fr321],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[fr31,fr2,fr65,fr14,fr308,fr309,fr310,fr311,fr312,fr323,fr324],[5,29,45,36,3,18,(-12),9,43,108,54]⟩]
private theorem frk9:FQ.allOk 10 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12],[1,20817971,60315513,60314563,14137128,5108146,4514491,3354572,18056664,117820049,3354572,(-55210483),5015738126]⟩,⟨[fr0,fr1,fr13,fr14,fr3,fr4,fr15,fr5,fr6,fr16,fr11,fr17],[10,208179710,42258849,150012972,422578990,471950892,50157381260,662575502,78690630,305747021,278089790,1053020109]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr15,fr5,fr7,fr8,fr9,fr11,fr18,fr19],[1,20817971,77213558,69343545,5108146,5015738126,5108146,7869063,19216583,143747076,(-81137510),7869063,27086946]⟩,⟨[fr0,fr1,fr14,fr3,fr4,fr15,fr5,fr20,fr6,fr11,fr21,fr22,fr17],[7,145725797,109486819,213778318,416870338,35110166882,281837947,82026975,55083441,545159446,295811943,106892484,951136991]⟩,⟨[fr0,fr1,fr31,fr3,fr15,fr5,fr7,fr8,fr10,fr11,fr19,fr32,fr33],[2,41635942,435471938,148903382,10031476252,10216292,166940577,499859522,166940577,(-166969478),228106096,151202451,292188610]⟩,⟨[fr0,fr1,fr34,fr2,fr3,fr4,fr15,fr5,fr8,fr9,fr11,fr35],[1,20817971,20127432,53606369,53605419,20846272,5015738126,5108146,11347520,104401761,(-41792195),7869063]⟩,⟨[fr270,fr1,fr2,fr14,fr3,fr4,fr5,fr6,fr7,fr9,fr10,fr11,fr12],[4,205886240,946057592,95201762,321554340,150311314,150308712,1301,27553775,1172405968,27553775,(-538571656),20055110152]⟩,⟨[fr270,fr1,fr13,fr14,fr3,fr4,fr15,fr5,fr6,fr9,fr271,fr17],[5,257357800,118257199,69629441,401942925,138516381,25068887690,187885890,34443845,674035691,298931297,791471769]⟩,⟨[fr270,fr1,fr31,fr2,fr3,fr4,fr15,fr5,fr7,fr9,fr11,fr18,fr19],[1,51471560,30688559,250291936,56588795,37577178,5013777538,37577178,6888769,299991562,(-141532984),6888769,6890070]⟩,⟨[fr270,fr1,fr31,fr2,fr15,fr5,fr7,fr9,fr10,fr11,fr21,fr32,fr272],[1,51471560,5232928,86203084,5013777538,37577178,25677358,293101492,100833015,(-134642914),75155657,18788589,94165973]⟩,⟨[fr270,fr1,fr2,fr3,fr4,fr15,fr5,fr7,fr8,fr11,fr21,fr22,fr182],[3,154414680,1030197160,1141136538,412723096,15041332614,112731534,20666307,879304476,775367296,579316817,299991562,1271361715]⟩,⟨[fr270,fr1,fr34,fr2,fr14,fr3,fr4,fr15,fr5,fr247,fr11,fr21,fr35],[5,257357800,1465507460,651476556,453434357,136395208,787869014,25068887690,187885890,265547717,792292890,265547717,299991562]⟩]
private theorem frk10:FQ.allOk 12 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr0,fr1,fr36,fr2,fr37,fr3,fr4,fr5,fr38,fr7,fr39,fr9,fr10,fr40],[2,41635942,2600,138688990,54171292,138687090,10216292,20073168796,10031476252,15738126,73268447,271756026,15738126,73268447]⟩,⟨[fr0,fr1,fr34,fr31,fr3,fr4,fr5,fr38,fr6,fr39,fr8,fr41,fr42],[1,20817971,108534388,15994805,18804832,55646859,10036584398,5015738126,7869063,31304783,27342325,34800587,31304783]⟩,⟨[fr270,fr1,fr36,fr31,fr2,fr3,fr4,fr5,fr38,fr7,fr39,fr9,fr10,fr40],[2,102943120,2602,47599580,473028796,113177590,75154356,20130264508,10027555076,13777538,134644215,586205586,13777538,134644215]⟩,⟨[fr270,fr1,fr34,fr2,fr14,fr4,fr5,fr38,fr6,fr39,fr271,fr41,fr42],[1,51471560,293101492,75737228,37577328,131743301,10065132254,5013777538,6888769,79229289,24381962,80388585,79229289]⟩]
private theorem frk11:FQ.allOk 13 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr43,fr1,fr34,fr37,fr44,fr3,fr4,fr5,fr38,fr45,fr6,fr39,fr46,fr47],[1,20817971,29834014,11347520,104401761,53605419,20846272,10191781551,5015738126,155197153,7869063,31304833,50,31304783]⟩,⟨[fr43,fr1,fr31,fr3,fr5,fr38,fr45,fr48,fr6,fr39,fr46,fr49,fr50,fr51],[2,41635942,209825542,148903382,20632696346,10031476252,267338940,292188610,15738126,100,100,232520582,333881154,83484739]⟩,⟨[fr43,fr1,fr31,fr13,fr3,fr4,fr52,fr5,fr38,fr6,fr39,fr46,fr53,fr54],[2,41635942,27039842,9933146,57475956,91427426,59668028,20073168796,10031476252,15738126,100,100,27808979,134149818]⟩,⟨[fr43,fr1,fr34,fr37,fr3,fr4,fr15,fr5,fr6,fr39,fr46,fr53,fr55,fr56],[2,41635942,59668028,22695040,2809077,146094305,10031476252,10216292,15738126,100,100,62609566,104401761,(-107212738)]⟩,⟨[fr43,fr1,fr34,fr37,fr3,fr4,fr5,fr38,fr45,fr6,fr39,fr46,fr57,fr58],[2,41635942,59668028,22695040,107210838,41692544,20383563102,10031476252,310394306,15738126,41792295,100,208803522,41792195]⟩,⟨[fr43,fr1,fr2,fr59,fr14,fr5,fr38,fr6,fr39,fr46,fr60,fr61,fr62,fr63,fr64],[2,41635942,394271838,113184526,298162298,20073168796,10031476252,15738126,65609006,345705208,223532840,(-336717366),140048101,163864812,475734408]⟩,⟨[fr43,fr34,fr3,fr4,fr5,fr38,fr6,fr74,fr46,fr61,fr54,fr62,fr72,fr75,fr76],[4,258538404,75219328,222587436,40146337592,20062952504,31476252,83271884,222474432,(-69601174),109369300,90418545,93812268,69601174,41634542]⟩,⟨[fr43,fr1,fr31,fr59,fr3,fr4,fr5,fr38,fr6,fr46,fr60,fr54,fr62,fr80,fr81],[5,104089855,89614109,37869963,76591671,288453032,50182921990,25078690630,39345315,125219282,3606876,81409173,62609641,62609516,41476839]⟩,⟨[fr43,fr34,fr31,fr3,fr4,fr5,fr38,fr7,fr74,fr46,fr61,fr54,fr62,fr82,fr76],[2,155499412,57398218,42855706,106047676,20073168796,10031476252,15738126,41635942,105991174,(-32177566),75668818,46520783,47915692,28686334]⟩,⟨[fr43,fr1,fr36,fr31,fr3,fr4,fr5,fr38,fr6,fr46,fr61,fr54,fr62,fr83,fr84],[2,41635942,9933146,46906134,37609664,111293718,20073168796,10031476252,15738126,69601274,(-34800587),54684650,27808979,13983316,34800587]⟩,⟨[fr43,fr34,fr2,fr37,fr59,fr4,fr5,fr38,fr6,fr74,fr46,fr61,fr62,fr85,fr86],[2,178115174,124067200,28313194,112828992,148903382,20073168796,10031476252,15738126,41635942,148846880,(-53605419),65418643,59223573,23626348]⟩,⟨[fr43,fr1,fr34,fr31,fr2,fr14,fr4,fr5,fr38,fr6,fr46,fr60,fr61,fr62,fr94],[10,208179710,89536618,4971946,4981446,90356376,417266242,100365843980,50157381260,78690630,417607544,208803522,(-208803522),208646069,315406]⟩,⟨[fr43,fr1,fr36,fr3,fr5,fr7,fr39,fr49,fr95,fr61,fr96,fr54,fr97,fr98,fr12],[6,124907826,3406862,446710146,30648876,47214378,215555,145948374,267061568,848399082,30648876,1353630192,250454217,751147096,30094428756]⟩,⟨[fr43,fr1,fr31,fr3,fr15,fr5,fr6,fr39,fr95,fr61,fr54,fr97,fr98,fr99,fr100],[18,374723478,63806236,1340130438,90283286268,91946628,141643134,646665,751488198,2629697490,4445150048,751362651,2253441288,321647246,53585650]⟩,⟨[fr43,fr1,fr34,fr3,fr15,fr5,fr7,fr39,fr95,fr61,fr96,fr54,fr97,fr98,fr101],[6,124907826,69567325,446710146,30094428756,30648876,47214378,215555,267061568,848399082,30648876,1572552753,250454217,751147096,72974187]⟩,⟨[fr43,fr1,fr3,fr15,fr5,fr7,fr49,fr95,fr61,fr54,fr98,fr124,fr17,fr125,fr86],[1,20817971,74451691,5015738126,5108146,7869063,24324729,53023838,83455838,225605032,69534690,57359208,225463591,83484739,69534690]⟩,⟨[fr43,fr1,fr31,fr3,fr15,fr5,fr7,fr95,fr61,fr54,fr98,fr124,fr17,fr136,fr137],[3,62453913,177480030,223355073,15047214378,15324438,23607189,75586775,250367514,749789283,208604070,5108146,19023413,250454217,208604070]⟩,⟨[fr43,fr1,fr31,fr3,fr15,fr5,fr7,fr95,fr61,fr54,fr98,fr124,fr17,fr146,fr147],[3,62453913,177480030,223355073,15047214378,15324438,23607189,75586775,250367514,749789283,208604070,5108146,19023413,250454217,208604070]⟩,⟨[fr43,fr1,fr3,fr15,fr5,fr7,fr49,fr95,fr61,fr54,fr98,fr124,fr17,fr150,fr151],[1,20817971,74451691,5015738126,5108146,7869063,24324729,53023838,83455838,225605032,69534690,57359208,225463591,83484739,69534690]⟩,⟨[fr43,fr1,fr31,fr3,fr15,fr5,fr7,fr95,fr61,fr54,fr98,fr124,fr17,fr159,fr160],[3,62453913,177480030,223355073,15047214378,15324438,23607189,75586775,250367514,749789283,208604070,5108146,19023413,250454217,208604070]⟩,⟨[fr43,fr1,fr3,fr15,fr5,fr7,fr49,fr95,fr61,fr54,fr97,fr98,fr124,fr17,fr161],[6,124907826,446710146,30094428756,30648876,47214378,145948374,318143028,1001643462,1353630192,250454217,751147096,10216292,17025722,215555]⟩,⟨[fr43,fr1,fr34,fr3,fr15,fr5,fr7,fr95,fr61,fr54,fr98,fr175,fr32,fr176,fr76],[2,41635942,159776267,148903382,10031476252,10216292,187815750,48688468,166911676,438145439,139069380,61714083,172077624,166969478,139069380]⟩,⟨[fr43,fr1,fr3,fr15,fr5,fr7,fr95,fr61,fr54,fr98,fr175,fr19,fr198,fr199,fr200],[3,62453913,223355073,15047214378,15324438,23607189,75586775,250367514,661049268,208604070,88740015,247196632,5108146,250454217,208604070]⟩,⟨[fr43,fr1,fr3,fr15,fr5,fr7,fr95,fr61,fr54,fr98,fr175,fr19,fr198,fr215,fr216],[3,62453913,223355073,15047214378,15324438,23607189,75586775,250367514,661049268,208604070,88740015,247196632,5108146,250454217,208604070]⟩,⟨[fr43,fr1,fr34,fr37,fr3,fr15,fr5,fr7,fr95,fr61,fr54,fr98,fr198,fr218,fr147],[1,20817971,201138862,24324729,74451691,5015738126,5108146,7869063,53023838,83455838,225605032,69534690,57359208,83484739,69534690]⟩,⟨[fr43,fr1,fr37,fr3,fr15,fr5,fr7,fr95,fr61,fr54,fr97,fr98,fr19,fr198,fr232],[6,124907826,145948374,446710146,30094428756,30648876,47214378,318143028,1001643462,1353630192,250454217,751147096,128922652,10216292,215555]⟩,⟨[fr43,fr1,fr36,fr3,fr15,fr5,fr7,fr39,fr49,fr61,fr96,fr54,fr97,fr98,fr238],[10,208179710,361760194,744516910,50157381260,51081460,78690630,89379781,243247290,(-54840154),318143028,2256050320,417423695,1162891304,133530784]⟩,⟨[fr43,fr1,fr37,fr3,fr15,fr5,fr7,fr39,fr61,fr96,fr54,fr97,fr98,fr19,fr244],[10,208179710,243247290,744516910,50157381260,51081460,78690630,89379781,(-54840154),318143028,2256050320,417423695,1162891304,605007484,133530784]⟩,⟨[fr43,fr1,fr3,fr15,fr5,fr247,fr49,fr61,fr96,fr54,fr97,fr98,fr35,fr248,fr249],[12,249815652,893420292,60188857512,61297752,90692411,477017915,(-88147769),418795867,2522139217,502180755,1506542265,185121167,7654935,2544642]⟩,⟨[fr43,fr1,fr34,fr37,fr3,fr15,fr5,fr61,fr96,fr54,fr98,fr35,fr248,fr250,fr86],[5,104089855,1422274479,160968960,372258455,25078690630,25540730,(-417423695),166940577,1088679845,605052841,39345315,772138173,417423695,605052841]⟩,⟨[fr43,fr1,fr36,fr3,fr15,fr5,fr247,fr49,fr61,fr96,fr54,fr97,fr98,fr35,fr94],[18,374723478,10220586,1340130438,90283286268,91946628,125418434,704906690,(-125418434),626069764,3793829008,751362651,2253441288,267061568,646665]⟩,⟨[fr43,fr1,fr36,fr3,fr15,fr5,fr7,fr49,fr61,fr96,fr54,fr97,fr98,fr83,fr251],[10,208179710,361760194,744516910,50157381260,51081460,78690630,243247290,78690630,318143028,2256050320,417423695,1162891304,89379781,267061568]⟩]
private theorem frk12:FQ.allOk 14 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr43,fr34,fr37,fr3,fr4,fr5,fr38,fr6,fr39,fr95,fr60,fr61,fr54,fr252,fr253],[12,23985514,10793655,267135273,375531849,120439012776,60188857512,94428756,166554568,208646069,125376585,500561622,984729741,(-83277284),(-249815652)]⟩,⟨[fr43,fr34,fr37,fr3,fr4,fr5,fr6,fr74,fr39,fr95,fr60,fr61,fr54,fr254,fr12],[12,23985514,10793655,267135273,375531849,61297752,94428756,249815652,16200,208646069,125376585,500561622,984729741,(-83277284),60188857512]⟩,⟨[fr43,fr31,fr2,fr3,fr4,fr15,fr5,fr6,fr74,fr39,fr61,fr255,fr254,fr99,fr17],[6,140560949,170283610,196255929,250454217,30094428756,30648876,47214378,124907826,8100,41634742,167011327,(-41638642),41634742,220638826]⟩,⟨[fr43,fr37,fr3,fr4,fr15,fr5,fr6,fr74,fr39,fr60,fr61,fr54,fr254,fr100,fr19],[6,109719862,29244602,83442890,30094428756,30648876,47214378,124907826,8100,167011327,41634742,179395767,(-41638642),208646069,405299381]⟩,⟨[fr43,fr34,fr31,fr2,fr14,fr4,fr15,fr5,fr7,fr74,fr39,fr61,fr254,fr256,fr257],[2,634656332,100253924,403488102,148807062,297710444,10031476252,10216292,15738126,41635942,214228405,(-271756026),(-585148094),287494152,214225705]⟩,⟨[fr43,fr34,fr3,fr4,fr15,fr5,fr7,fr74,fr39,fr95,fr61,fr54,fr254,fr101,fr258],[2,21486393,138687090,10216292,10031476252,10216292,15738126,41635942,2700,95831384,303232278,478210937,181502978,19216583,73268447]⟩,⟨[fr43,fr37,fr3,fr4,fr15,fr5,fr7,fr74,fr39,fr49,fr95,fr61,fr54,fr254,fr259],[6,80077877,196255929,250454217,30094428756,30648876,47214378,124907826,8100,255026962,214225705,470086152,162656859,(-41638642),219805341]⟩,⟨[fr43,fr34,fr37,fr3,fr4,fr5,fr38,fr6,fr74,fr39,fr95,fr60,fr61,fr54,fr260],[12,23985514,10793655,267135273,375531849,120439012776,60188857512,94428756,166538368,166570768,208646069,125376585,500561622,984729741,83277284]⟩,⟨[fr43,fr1,fr31,fr3,fr4,fr15,fr5,fr6,fr39,fr46,fr49,fr61,fr56,fr261,fr262],[4,83271884,503004266,130837286,166969478,20062952504,20432584,31476252,83584590,83584590,297956082,(-41792195),33885050,166853874,208646069]⟩,⟨[fr43,fr1,fr34,fr31,fr3,fr4,fr15,fr5,fr6,fr46,fr61,fr56,fr261,fr62,fr83],[10,208179710,298340140,95328322,118447146,626069764,50157381260,51081460,78690630,417607544,(-208803522),(-4981446),(-208803522),208646069,315406]⟩,⟨[fr43,fr1,fr34,fr31,fr3,fr15,fr5,fr7,fr39,fr61,fr255,fr56,fr261,fr97,fr98],[6,124907826,179004084,182410946,446710146,30094428756,30648876,47214378,215555,375573698,626069764,(-1004700490),328359320,250454217,751147096]⟩,⟨[fr43,fr34,fr31,fr3,fr4,fr15,fr5,fr6,fr7,fr39,fr61,fr255,fr56,fr252,fr253],[6,179004084,98926207,196255929,250454217,30094428756,30648876,5579636,41634742,83277284,41634742,208646069,(-336822578),(-41638642),(-124907826)]⟩,⟨[fr43,fr34,fr31,fr3,fr4,fr15,fr5,fr6,fr7,fr74,fr39,fr61,fr255,fr56,fr254],[6,179004084,98926207,196255929,250454217,30094428756,30648876,5579636,41634742,124907826,8100,41634742,208646069,(-336822578),(-41638642)]⟩,⟨[fr43,fr34,fr31,fr3,fr4,fr15,fr5,fr6,fr74,fr39,fr61,fr255,fr56,fr261,fr260],[6,179004084,98926207,196255929,250454217,30094428756,30648876,47214378,83269184,83285384,41634742,208646069,(-336822578),41634742,41638642]⟩,⟨[fr273,fr1,fr34,fr31,fr44,fr3,fr4,fr5,fr38,fr6,fr39,fr46,fr54,fr47],[1,51471560,293101442,37577328,265547717,42811257,51354716,10065132254,5013777538,6888769,79336976,107687,294581036,79229289]⟩,⟨[fr273,fr1,fr31,fr115,fr3,fr52,fr5,fr38,fr6,fr39,fr46,fr274,fr54,fr51],[2,102943120,811668954,150311414,188331946,586202884,20130264508,10027555076,13777538,215374,215374,839223730,999999800,209798571]⟩,⟨[fr273,fr1,fr34,fr31,fr3,fr4,fr15,fr5,fr275,fr6,fr39,fr46,fr56,fr47],[1,51471560,293101442,37577328,42811257,51354716,5013777538,303124895,265547717,6888769,79336976,107687,294581036,79229289]⟩,⟨[fr273,fr1,fr34,fr31,fr3,fr15,fr5,fr6,fr39,fr46,fr56,fr276,fr50,fr51],[2,102943120,586202884,811668954,188331946,10027555076,75154356,13777538,215374,215374,999999800,736514298,839223730,209798571]⟩,⟨[fr273,fr1,fr31,fr3,fr15,fr5,fr6,fr39,fr46,fr49,fr53,fr274,fr56,fr281],[1,51471560,480990184,94165973,5013777538,37577178,6888769,107687,107687,75155707,79229289,419611865,424844193,368257149]⟩,⟨[fr273,fr1,fr34,fr31,fr3,fr4,fr5,fr38,fr6,fr39,fr46,fr53,fr227,fr54],[1,51471560,293101442,303125045,42811257,51354716,10065132254,5013777538,6888769,107687,107687,79229289,265547717,294581036]⟩,⟨[fr273,fr1,fr34,fr14,fr4,fr15,fr5,fr6,fr39,fr46,fr53,fr283,fr64,fr56],[2,102943120,586202884,179925203,368257149,10027555076,75154356,13777538,215374,215374,158458578,265547717,104770547,(-473028796)]⟩,⟨[fr273,fr1,fr34,fr37,fr4,fr5,fr38,fr275,fr6,fr39,fr46,fr283,fr72,fr47],[1,51471560,293101442,123336008,94165973,10245057457,5013777538,179925203,6888769,79336976,107687,42811257,160913336,79229289]⟩,⟨[fr273,fr1,fr34,fr37,fr3,fr4,fr5,fr38,fr6,fr39,fr46,fr53,fr72,fr287],[1,51471560,293101442,294581036,42811257,51354716,10065132254,5013777538,6888769,107687,107687,79229289,597706081,265547717]⟩,⟨[fr273,fr1,fr34,fr14,fr3,fr4,fr5,fr38,fr45,fr6,fr39,fr46,fr57,fr58],[2,102943120,586202884,75154656,160777170,102709432,20719426580,10027555076,589162072,13777538,107304513,215374,531095434,107089139]⟩,⟨[fr273,fr1,fr36,fr2,fr59,fr14,fr4,fr5,fr38,fr6,fr39,fr46,fr49,fr61,fr288],[1,51471560,155573738,1577902754,685203751,274105899,368271872,10065132254,5013777538,6888769,317024843,317024843,604815166,(-158458578),526745173]⟩,⟨[fr273,fr34,fr2,fr14,fr4,fr5,fr38,fr6,fr74,fr46,fr60,fr61,fr62,fr75,fr76],[24,6586381624,2713799440,2383128928,2713786240,241563174096,120330660912,165330456,1235317440,3683838004,964663020,(-1222968038),1290018917,258305018,131517270]⟩,⟨[fr273,fr1,fr34,fr2,fr59,fr14,fr4,fr5,fr38,fr6,fr46,fr60,fr61,fr62,fr83],[10,514715600,2658224004,1302953112,258305018,906868714,1302947612,100651322540,50137775380,68887690,1063267738,272790416,(-531095434),526745173,9777392]⟩,⟨[fr273,fr1,fr34,fr37,fr3,fr5,fr7,fr39,fr95,fr61,fr96,fr54,fr97,fr98,fr12],[6,308829360,858008104,41331714,564995838,225463068,41332614,4966937,449674412,1390355850,225463068,2958667686,629395713,1883220202,30082665228]⟩,⟨[fr273,fr1,fr2,fr3,fr15,fr5,fr6,fr39,fr95,fr61,fr255,fr97,fr98,fr99,fr100],[6,308829360,429515162,564995838,30082665228,225463068,41332614,4966937,1261180,944455522,632543686,629395713,1883220202,41332164,899339818]⟩,⟨[fr273,fr1,fr34,fr31,fr3,fr15,fr5,fr6,fr39,fr95,fr61,fr54,fr97,fr98,fr290],[6,308829360,970739638,71399820,564995838,30082665228,225463068,41332614,4966937,787869014,2517671190,2999999400,629395713,1883220202,154064148]⟩,⟨[fr273,fr1,fr31,fr3,fr15,fr5,fr7,fr39,fr61,fr54,fr97,fr98,fr101,fr291,fr100],[18,926488080,636327226,1694987514,90247995684,676389204,123997842,14900811,2825799486,5665651520,1888187139,5649660606,1392867404,2025412440,4727214084]⟩,⟨[fr273,fr1,fr34,fr31,fr15,fr5,fr7,fr39,fr61,fr96,fr54,fr97,fr98,fr272,fr244],[10,514715600,830447624,872773540,50137775380,375771780,68887690,158169699,(-155949516),825446192,4999999000,1048992855,2988808866,941659730,224837206]⟩]
private theorem frk13:FQ.allOk 14 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr273,fr1,fr34,fr31,fr15,fr5,fr7,fr95,fr61,fr54,fr97,fr98,fr272,fr292,fr293],[9,463244040,1457188616,785496186,45123997842,338194602,61998921,1238169288,3945604086,4499999100,979187279,2937561837,847493757,98909882,70187419]⟩,⟨[fr273,fr1,fr34,fr31,fr15,fr5,fr7,fr95,fr61,fr96,fr54,fr97,fr98,fr272,fr83],[6,308829360,858008104,523664124,30082665228,225463068,41332614,449674412,1390355850,225463068,2999999400,629395713,1883220202,564995838,4966937]⟩,⟨[fr273,fr1,fr3,fr15,fr5,fr7,fr39,fr49,fr95,fr61,fr54,fr97,fr98,fr259,fr298],[8,411772480,753327784,40110220304,300617424,55110152,756072431,3051233376,2099303064,5754296950,948765824,1288864193,3110520148,1498062212,899339818]⟩,⟨[fr273,fr1,fr34,fr3,fr15,fr5,fr7,fr95,fr61,fr54,fr97,fr98,fr175,fr32,fr176],[10,514715600,1447678075,941659730,50137775380,375771780,266707454,1309803732,4186184776,4935532213,1044025918,3132077754,64466787,197819764,9933874]⟩,⟨[fr273,fr1,fr34,fr37,fr3,fr15,fr5,fr7,fr39,fr61,fr96,fr54,fr97,fr98,fr244],[10,514715600,830447624,68886190,941659730,50137775380,375771780,68887690,158169699,(-155949516),825446192,4931112810,1048992855,2988808866,224837206]⟩,⟨[fr273,fr1,fr34,fr37,fr3,fr15,fr5,fr247,fr61,fr96,fr54,fr97,fr98,fr35,fr83],[18,926488080,2124349900,573669554,1694987514,90247995684,676389204,325676570,(-325676570),1575738028,8426328646,1888187139,5649660606,449674412,14900811]⟩,⟨[fr273,fr34,fr31,fr14,fr4,fr5,fr38,fr6,fr39,fr95,fr60,fr61,fr54,fr252,fr253],[12,2669204714,322128186,450067167,937524009,120781587048,60165330456,82665228,415990904,526745173,321267417,1258968102,964833096,(-207995452),(-617658720)]⟩,⟨[fr273,fr34,fr2,fr59,fr14,fr4,fr5,fr38,fr6,fr74,fr39,fr60,fr61,fr254,fr257],[10,2658224004,1302953112,258305018,906868714,1302947612,100651322540,50137775380,68887690,514715600,532018203,272790416,(-531095434),(-1577983338),526745173]⟩,⟨[fr273,fr34,fr31,fr3,fr4,fr5,fr7,fr74,fr39,fr95,fr61,fr54,fr254,fr258,fr12],[6,1158625528,184131354,339532770,225463068,225463068,41332614,308829360,3163818,599983124,1841281986,2098147128,973155994,403932645,30082665228]⟩,⟨[fr273,fr34,fr4,fr5,fr6,fr74,fr39,fr95,fr60,fr61,fr54,fr254,fr258,fr307,fr12],[6,1077203906,82664328,225463068,41332614,308829360,3163818,595782232,241165755,1546180941,1704679068,710843954,305565630,155543241,30082665228]⟩,⟨[fr273,fr15,fr5,fr6,fr74,fr39,fr95,fr60,fr61,fr255,fr54,fr254,fr258,fr99,fr100],[2,10027555076,75154356,13777538,102943120,1054606,31809051,94165973,252041192,53904607,170714856,273687686,115632598,13777388,237002624]⟩,⟨[fr273,fr34,fr3,fr15,fr5,fr6,fr95,fr61,fr54,fr254,fr314,fr307,fr64,fr315,fr76],[3,2189435745,282497919,15041332614,112731534,20666307,419611865,629439882,1499999700,419069839,51471560,470951858,41332164,629395713,1257209517]⟩,⟨[fr273,fr34,fr3,fr15,fr5,fr6,fr95,fr61,fr54,fr254,fr314,fr307,fr64,fr317,fr86],[3,2189435745,282497919,15041332614,112731534,20666307,419611865,629439882,1499999700,419069839,51471560,470951858,41332164,629395713,1257209517]⟩,⟨[fr273,fr34,fr3,fr15,fr5,fr6,fr95,fr61,fr54,fr254,fr314,fr307,fr64,fr319,fr200],[3,2189435745,282497919,15041332614,112731534,20666307,419611865,629439882,1499999700,419069839,51471560,470951858,41332164,629395713,1257209517]⟩,⟨[fr273,fr34,fr3,fr15,fr5,fr6,fr95,fr61,fr54,fr254,fr314,fr307,fr64,fr322,fr137],[3,2189435745,282497919,15041332614,112731534,20666307,419611865,629439882,1499999700,419069839,51471560,470951858,41332164,629395713,1257209517]⟩,⟨[fr273,fr34,fr3,fr15,fr5,fr6,fr95,fr61,fr54,fr254,fr314,fr307,fr64,fr325,fr326],[3,2189435745,282497919,15041332614,112731534,20666307,419611865,629439882,1499999700,419069839,51471560,470951858,41332164,629395713,1257209517]⟩,⟨[fr273,fr34,fr14,fr15,fr5,fr6,fr74,fr95,fr60,fr61,fr54,fr254,fr307,fr64,fr327],[6,1022094354,693795588,30082665228,225463068,41332614,308829360,419626588,629395713,629484051,482416548,(-103997726),312508003,776459916,3163818]⟩,⟨[fr273,fr34,fr31,fr3,fr5,fr38,fr6,fr74,fr39,fr61,fr54,fr254,fr258,fr290,fr329],[6,182870624,2435006862,564995838,60390793524,30082665228,41332614,308829360,3163818,2517671190,2999999400,1574390842,629395713,2517671190,1575738028]⟩,⟨[fr273,fr3,fr4,fr15,fr5,fr7,fr74,fr39,fr49,fr61,fr54,fr254,fr258,fr291,fr100],[6,226796733,338199105,30082665228,225463068,41332614,308829360,3163818,265537054,491001022,369593073,672526562,291196608,562404445,1012072853]⟩,⟨[fr273,fr34,fr4,fr15,fr5,fr74,fr39,fr95,fr61,fr54,fr254,fr258,fr291,fr335,fr72],[6,1441569503,564995838,30082665228,225463068,308829360,3163818,317039149,822683676,740016048,67735274,64399875,128433771,41332614,353897739]⟩,⟨[fr273,fr34,fr31,fr2,fr14,fr4,fr15,fr5,fr74,fr39,fr254,fr336,fr335,fr337],[18,4744730522,1446994530,1070686560,822683676,2517671190,90247995684,676389204,926488080,9491454,(-1990617314),629484051,123997842,531095434]⟩,⟨[fr273,fr34,fr37,fr3,fr15,fr5,fr7,fr74,fr39,fr95,fr61,fr96,fr54,fr254,fr338],[6,858008104,41331714,564995838,30082665228,225463068,41332614,308829360,632559531,449674412,1390355850,225463068,2958667686,1574390842,629395713]⟩,⟨[fr273,fr34,fr31,fr14,fr4,fr5,fr38,fr7,fr74,fr39,fr95,fr60,fr61,fr54,fr260],[12,2586539486,239462958,532732395,854858781,120781587048,60165330456,82665228,409663268,422318540,526745173,403932645,1258968102,964833096,207995452]⟩,⟨[fr273,fr1,fr34,fr31,fr14,fr4,fr15,fr5,fr6,fr39,fr46,fr61,fr56,fr261,fr62],[10,514715600,2931014420,272790416,634078298,1575738028,50137775380,375771780,68887690,9777392,1063267738,(-531095434),(-1302953112),(-531095434),526745173]⟩,⟨[fr273,fr1,fr34,fr31,fr3,fr15,fr5,fr6,fr39,fr61,fr255,fr56,fr261,fr97,fr98],[6,308829360,1758608652,859268834,564995838,30082665228,225463068,41332614,4966937,941933162,1575738028,(-3302952712),941933162,629395713,1883220202]⟩,⟨[fr273,fr34,fr31,fr14,fr4,fr15,fr5,fr7,fr39,fr61,fr255,fr56,fr261,fr252,fr253],[6,1758608652,585070388,64399875,629395713,30082665228,225463068,41332614,207995452,102738878,526745173,(-1624564144),61406264,(-103997726),(-308829360)]⟩,⟨[fr273,fr34,fr31,fr14,fr4,fr15,fr5,fr7,fr74,fr39,fr61,fr255,fr56,fr261,fr254],[6,1758608652,585070388,64399875,629395713,30082665228,225463068,41332614,308829360,3163818,102738878,526745173,(-1624564144),61406264,(-103997726)]⟩,⟨[fr273,fr34,fr31,fr14,fr4,fr15,fr5,fr6,fr74,fr39,fr61,fr255,fr56,fr261,fr260],[6,1758608652,585070388,64399875,629395713,30082665228,225463068,41332614,204831634,211159270,102738878,526745173,(-1624564144),102738878,103997726]⟩]
private theorem frk14:FQ.allOk 14 frc14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem planE256spread0x66 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 0 ζ h.q.hc h.q.hv.1 h.bi h.so un yn ay ez erz az d0x0 d1x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 1 ζ h.q.hc h.q.hs h.b0 h.bi h.so h.pay.pole.1 un yn ezr d0x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 2 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 3 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un av yn d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 d0x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un ez erz d0x0 d3x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 3 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un av yn d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 d0x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un ez erz d0x0 d3x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 3 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un av yn d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 d0x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un ez erz d0x0 d3x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 3 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un av yn d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 d0x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un ez erz d0x0 d3x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 3 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un av yn d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 d0x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un ez erz d0x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so un ut ay hmin erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hmin ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (-1) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by omega) (-1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so un ut uv yn hmin hg d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 1 ζ h.q.hc h.q.hi h.bi un ut uv ue yn hmin hg ie d1x0 d2x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 2 ζ h.q.hc h.q.hi h.q.hs h.bi h.so re un ut yn hmin hg d0x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 un yn hmin hg d0x0 d1x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut uv yn hmin hg hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 htri (by decide) (51) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 5 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 un ut yn hmin hg la high.eq d1x0 d2x0 d3x0
     ·rcases splitMultiple53 hkpe (by decide) (38) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 0 h.q.hv.1 h.q.ha h.b0 h.so hmin hg ie high.eq d2x0 d3x0 d4x0
      ·rcases splitMultiple53 h.hd (by decide) (16) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 6 ζ h.q.he.2 h.bi h.so un ut yn cm hg high.eq d0x0 d1x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0 d5x0
    ·rcases splitMultiple53 hkpe (by decide) (39) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 7 ζ h.q.hc h.q.hi h.q.ha h.bi h.so un ut yn hg la d0x0 d1x0 d2x0 d3x0
     ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 8 ζ h.q.he.2 h.q.hi h.bi h.so un ut ay cm hg high.eq d0x0 d1x0 d3x0 d4x0
      ·rcases splitMultiple53 hgap (by decide) (27) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so un ut yn hg high.eq d0x0 d1x0 d4x0 d5x0
       ·rcases splitMultiple53 hkpe (by decide) (42) with d6x0|d6x0
        ·rcases splitMultiple53 h.hd (by decide) (17) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 10 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.so un ut yn cm hg high.eq d1x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 2 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq d5x0 d6x0 d7x0
        ·rcases splitMultiple53 h.hd (by decide) (17) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 0 h.q.he.2 d1x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so un ut yn hg la high.eq d1x0 d7x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 12 ζ h.q.hc h.q.he.1 h.bi un ay hmin ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn hmin lm high.eq d0x0 d1x0 d2x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 14 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay hmin lm high.eq high.w5 d0x0 d1x0 d2x0 d3x1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 htri (by decide) (2) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·rcases step53 w (342) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 h.q.he.1 h.q.hv.1 hmin hg ie lm d3x1 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 h.q.hv.1 ie lm high.eq d2x0 d5x0 d6x0 d7x0 d8x0
          ·rcases splitMultiple53 hkpe (by decide) (57) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 0 h.q.he.1 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d8x0 d9x0
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 15 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d2x0 d5x0 d6x0 d9x0 d10x0
            ·rcases splitMultiple53 hrp (by decide) (-48) with d11x0|d11x0
             ·rcases splitMultiple53 hkpe (by decide) (61) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 1 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d11x0 d12x0
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d11x0 d13x0
               ·rcases step53 p (1988) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 3 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x3 d5x0 d6x0 d13x0 d14x0
                ·rcases step53 k (253) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 2 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d13x0 d15x0
                 ·rcases splitMultiple53 h.hd (by decide) (19) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 16 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d5x0 d6x0 d15x0 d16x0
                  ·rcases splitMultiple53 hrp (by decide) (-53) with d17x0|d17x0
                   ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d17x0 d18x0
                    ·rcases splitMultiple53 hrp (by decide) (-56) with d19x0|d19x0
                     ·rcases splitMultiple53 hkpe (by decide) (71) with d20x0|d20x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 3 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d19x0 d20x0
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 4 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d19x0 d21x0
                       ·rcases step53 k (293) with d22x0|d22x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 4 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d21x0 d22x0
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d5x0 d6x0 d22x0 d23x0
                         ·rcases splitMultiple53 hkpe (by decide) (77) with d24x0|d24x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 5 h.q.he.1 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d23x0 d24x0
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d25x0|d25x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 18 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d2x0 d5x0 d6x0 d24x0 d25x0
                           ·rcases splitMultiple53 hrp (by decide) (-64) with d26x0|d26x0
                            ·rcases splitMultiple53 hkpe (by decide) (81) with d27x0|d27x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 6 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d26x0 d27x0
                             ·rcases splitMultiple53 h.hd (by decide) (24) with d28x0|d28x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 5 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d26x0 d28x0
                              ·rcases step53 p (2628) with d29x0|d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 4 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x3 d5x0 d6x0 d28x0 d29x0
                               ·rcases step53 k (333) with d30x0|d30x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 7 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d28x0 d30x0
                                ·rcases splitMultiple53 h.hd (by decide) (25) with d31x0|d31x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 19 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d5x0 d6x0 d30x0 d31x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 20 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d6x0 d31x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 h.q.he.1 hg d5x0 d25x0 d26x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 2 h.q.he.1 hg d5x0 d18x0 d19x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 3 h.q.he.1 hg d5x0 d16x0 d17x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 4 h.q.he.1 hg d5x0 d10x0 d11x0
        ·rcases splitMultiple53 hkpe (by decide) (54) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 8 h.q.hv.1 hmin ie lm high.eq d1x0 d2x0 d3x1 d6x0 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 21 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d3x2 d4x0 d7x0 d8x0
          ·rcases step53 w (364) with d9x0|d9x0
           ·rcases splitMultiple53 hgap (by decide) (45) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 ay hg high.eq d3x1 d4x0 d6x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 1 h.q.hv.1 h.q.hv.2 ie lm high.eq d3x1 d9x0 d10x0
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 9 h.q.hv.1 h.q.hv.2 ay ie high.eq high.w5 d2x0 d4x0 d9x0 d10x0
            ·rcases splitMultiple53 htri (by decide) (1) with d11x0|d11x0
             ·rcases step53 k (239) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 10 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d10x0 d12x0
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 22 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d3x2 d6x0 d11x0 d12x0 d13x0
               ·rcases splitMultiple53 hrp (by decide) (-51) with d14x0|d14x0
                ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 6 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x1 d14x0 d15x0
                 ·rcases splitMultiple53 hgap (by decide) (53) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 hg high.eq d6x0 d11x0 d15x0 d16x0
                  ·rcases splitMultiple53 hkpe (by decide) (68) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 11 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x1 d16x0 d17x0
                   ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 7 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x1 d16x0 d18x0
                    ·rcases step53 p (2187) with d19x0|d19x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 5 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x3 d11x0 d18x0 d19x0
                     ·rcases step53 k (279) with d20x0|d20x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 12 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d18x0 d20x0
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 23 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d3x2 d6x0 d11x0 d20x0 d21x0
                       ·rcases splitMultiple53 hkpe (by decide) (74) with d22x0|d22x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 13 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d21x0 d22x0
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 24 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d11x0 d22x0 d23x0
                         ·rcases splitMultiple53 hgap (by decide) (61) with d24x0|d24x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 2 hg high.eq d6x0 d11x0 d23x0 d24x0
                          ·rcases splitMultiple53 hkpe (by decide) (78) with d25x0|d25x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 14 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x1 d24x0 d25x0
                           ·rcases splitMultiple53 h.hd (by decide) (23) with d26x0|d26x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 8 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x1 d24x0 d26x0
                            ·rcases step53 p (2507) with d27x0|d27x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 6 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x3 d11x0 d26x0 d27x0
                             ·rcases step53 w (513) with d28x0|d28x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 9 h.q.hv.1 hg ie lm d3x1 d6x0 d26x0 d28x0
                              ·rcases splitMultiple53 h.hd (by decide) (24) with d29x0|d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 10 h.q.hv.1 h.q.hv.2 lm high.eq d2x0 d11x0 d28x0 d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 25 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d1x0 d2x0 d6x0 d11x0 d29x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 5 hg d6x0 d11x0 d13x0 d14x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 3 ay high.eq d3x1 d4x0 d6x0 d11x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 4 h.q.he.1 ay high.eq d3x1 d4x0 d5x0
      ·rcases splitMultiple53 hgap (by decide) (41) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 26 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay hmin ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 15 h.q.hv.1 ya ie lm high.w5 d2x0 d4x0 d5x0 d6x0 d7x0
         ·rcases splitMultiple53 hgap (by decide) (42) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 27 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 16 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.w5 d2x0 d4x0 d6x0 d8x0
        ·rcases splitMultiple53 hrp (by decide) (-45) with d7x0|d7x0
         ·rcases splitMultiple53 hkpe (by decide) (58) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 28 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d7x0 d8x0
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 29 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un high.eq high.w5 d0x0 d2x0 d4x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 30 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 31 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d7x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 htri (by decide) (2) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·rcases step53 w (342) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 h.q.he.1 h.q.hv.1 hmin hg ie lm d3x1 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 h.q.hv.1 ie lm high.eq d2x0 d5x0 d6x0 d7x0 d8x0
          ·rcases splitMultiple53 hkpe (by decide) (57) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 0 h.q.he.1 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d8x0 d9x0
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 15 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d2x0 d5x0 d6x0 d9x0 d10x0
            ·rcases splitMultiple53 hrp (by decide) (-48) with d11x0|d11x0
             ·rcases splitMultiple53 hkpe (by decide) (61) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 1 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d11x0 d12x0
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d11x0 d13x0
               ·rcases step53 p (1988) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 3 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x3 d5x0 d6x0 d13x0 d14x0
                ·rcases step53 k (253) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 2 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d13x0 d15x0
                 ·rcases splitMultiple53 h.hd (by decide) (19) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 16 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d5x0 d6x0 d15x0 d16x0
                  ·rcases splitMultiple53 hrp (by decide) (-53) with d17x0|d17x0
                   ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d17x0 d18x0
                    ·rcases splitMultiple53 hrp (by decide) (-56) with d19x0|d19x0
                     ·rcases splitMultiple53 hkpe (by decide) (71) with d20x0|d20x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 3 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d19x0 d20x0
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 4 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d19x0 d21x0
                       ·rcases step53 k (293) with d22x0|d22x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 4 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d21x0 d22x0
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d5x0 d6x0 d22x0 d23x0
                         ·rcases splitMultiple53 hkpe (by decide) (77) with d24x0|d24x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 5 h.q.he.1 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d23x0 d24x0
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d25x0|d25x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 18 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d2x0 d5x0 d6x0 d24x0 d25x0
                           ·rcases splitMultiple53 hrp (by decide) (-64) with d26x0|d26x0
                            ·rcases splitMultiple53 hkpe (by decide) (81) with d27x0|d27x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 6 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d26x0 d27x0
                             ·rcases splitMultiple53 h.hd (by decide) (24) with d28x0|d28x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 5 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d26x0 d28x0
                              ·rcases step53 p (2628) with d29x0|d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 4 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x3 d5x0 d6x0 d28x0 d29x0
                               ·rcases step53 k (333) with d30x0|d30x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 7 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d28x0 d30x0
                                ·rcases splitMultiple53 h.hd (by decide) (25) with d31x0|d31x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 19 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d5x0 d6x0 d30x0 d31x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 20 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d6x0 d31x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 h.q.he.1 hg d5x0 d25x0 d26x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 2 h.q.he.1 hg d5x0 d18x0 d19x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 3 h.q.he.1 hg d5x0 d16x0 d17x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 4 h.q.he.1 hg d5x0 d10x0 d11x0
        ·rcases splitMultiple53 hkpe (by decide) (54) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 8 h.q.hv.1 hmin ie lm high.eq d1x0 d2x0 d3x1 d6x0 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 21 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d3x2 d4x0 d7x0 d8x0
          ·rcases step53 w (364) with d9x0|d9x0
           ·rcases splitMultiple53 hgap (by decide) (45) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 ay hg high.eq d3x1 d4x0 d6x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 1 h.q.hv.1 h.q.hv.2 ie lm high.eq d3x1 d9x0 d10x0
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 9 h.q.hv.1 h.q.hv.2 ay ie high.eq high.w5 d2x0 d4x0 d9x0 d10x0
            ·rcases splitMultiple53 htri (by decide) (1) with d11x0|d11x0
             ·rcases step53 k (239) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 10 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d10x0 d12x0
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 22 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d3x2 d6x0 d11x0 d12x0 d13x0
               ·rcases splitMultiple53 hrp (by decide) (-51) with d14x0|d14x0
                ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 6 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x1 d14x0 d15x0
                 ·rcases splitMultiple53 hgap (by decide) (53) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 hg high.eq d6x0 d11x0 d15x0 d16x0
                  ·rcases splitMultiple53 hkpe (by decide) (68) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 11 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x1 d16x0 d17x0
                   ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 7 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x1 d16x0 d18x0
                    ·rcases step53 p (2187) with d19x0|d19x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 5 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x3 d11x0 d18x0 d19x0
                     ·rcases step53 k (279) with d20x0|d20x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 12 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d18x0 d20x0
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 23 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d3x2 d6x0 d11x0 d20x0 d21x0
                       ·rcases splitMultiple53 hkpe (by decide) (74) with d22x0|d22x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 13 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d21x0 d22x0
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 24 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d11x0 d22x0 d23x0
                         ·rcases splitMultiple53 hgap (by decide) (61) with d24x0|d24x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 2 hg high.eq d6x0 d11x0 d23x0 d24x0
                          ·rcases splitMultiple53 hkpe (by decide) (78) with d25x0|d25x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 14 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x1 d24x0 d25x0
                           ·rcases splitMultiple53 h.hd (by decide) (23) with d26x0|d26x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 8 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x1 d24x0 d26x0
                            ·rcases step53 p (2507) with d27x0|d27x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 6 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x3 d11x0 d26x0 d27x0
                             ·rcases step53 w (513) with d28x0|d28x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 9 h.q.hv.1 hg ie lm d3x1 d6x0 d26x0 d28x0
                              ·rcases splitMultiple53 h.hd (by decide) (24) with d29x0|d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 10 h.q.hv.1 h.q.hv.2 lm high.eq d2x0 d11x0 d28x0 d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 25 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d1x0 d2x0 d6x0 d11x0 d29x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 5 hg d6x0 d11x0 d13x0 d14x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 3 ay high.eq d3x1 d4x0 d6x0 d11x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 4 h.q.he.1 ay high.eq d3x1 d4x0 d5x0
      ·rcases splitMultiple53 hgap (by decide) (41) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 26 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay hmin ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 15 h.q.hv.1 ya ie lm high.w5 d2x0 d4x0 d5x0 d6x0 d7x0
         ·rcases splitMultiple53 hgap (by decide) (42) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 27 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 16 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.w5 d2x0 d4x0 d6x0 d8x0
        ·rcases splitMultiple53 hrp (by decide) (-45) with d7x0|d7x0
         ·rcases splitMultiple53 hkpe (by decide) (58) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 28 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d7x0 d8x0
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 29 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un high.eq high.w5 d0x0 d2x0 d4x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 30 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 31 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d7x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 0 ζ h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hmin lm la high.eq d0x0 d2x0 d2x1
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 1 ζ h.q.he.2 h.q.hv.2 h.bi h.so un yn cm hmin lm la high.eq d0x0 d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 2 ζ h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un yn cm hmin high.eq high.w2 d2x0 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 3 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 un yn cm hmin la high.eq d0x0 d2x0 d3x2 d4x0
     ·rcases splitMultiple53 hb0 (by omega) (7) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 4 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay cm hmin high.eq d2x0 d3x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 5 ζ h.q.he.2 h.bi h.so h.pay.pole.1 un ay cm hmin lm high.eq d0x0 d2x0 d3x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 6 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 un ay cm hmin ie lm high.eq d0x0 d2x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 6 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 un ay cm hmin ie lm high.eq d0x0 d2x0 d3x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 7 ζ h.q.he.2 h.q.hv.2 h.bi h.so un ut yn cm hmin lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 hgap (by decide) (25) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 8 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un yn hmin hg ie high.eq d0x0 d0x1 d2x0
    ·rcases splitMultiple53 hkpe (by decide) (40) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 2 h.q.he.2 hg high.eq d0x1 d0x3 d1x0 d2x0 d3x0
     ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 5 h.q.he.2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un yn hg high.eq d0x0 d0x1 d1x0 d4x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ay hmin high.eq high.w2 d0x0 d0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 11 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un yn ay hmin high.eq high.w2 d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 12 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un yn ay cm hmin high.eq high.w2 d0x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 13 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un yn cm hmin high.eq high.w2 d0x0 d0x1 d2x1
theorem planE256spread1x66 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 6 ζ h.q.hc h.q.hv.1 h.b0 h.bi h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 7 ζ h.q.hc h.q.hs h.b0 h.bi h.so h.pay.pole.1 un yn erz kz d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 8 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 9 ζ h.q.hc h.q.hi h.q.hv.1 h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 10 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 9 ζ h.q.hc h.q.hi h.q.hv.1 h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 10 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 9 ζ h.q.hc h.q.hi h.q.hv.1 h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 10 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 9 ζ h.q.hc h.q.hi h.q.hv.1 h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 10 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 9 ζ h.q.hc h.q.hi h.q.hv.1 h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 10 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut ay hmin erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so un ut yn hmin kz kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (0) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 14 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.bi h.so un ut yn hmin hg d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 15 ζ h.q.hc h.q.hi h.q.hr h.bi re un ut yn hmin hg d1x0 d2x0 d3x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un uk yn hmin hg d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn hmin hg d2x0 d2x2 d3x0 d4x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.he.2 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn hmin hg ie d0x0 d1x0 d2x0 d4x0
   ·rcases step53 i (0) with d2x0|d2x0
    ·rcases step53 k (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.hv.1 h.b0 h.so d1x0 d2x0 d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hmin hg d0x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 20 ζ h.q.hc h.q.he.2 h.b0 h.so h.pay.pole.1 un yn hmin hg d0x0 d1x0 d2x0 d4x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 21 ζ h.q.hc h.q.he.2 h.q.hv.2 h.so un ut uk yn hmin hg d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 11 h.q.hv.1 h.q.hv.2 h.b0 h.so re ie d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 22 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hmin hg d0x0 d2x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 23 ζ h.q.hc h.q.he.2 h.b0 h.bi h.so un ut uv yn hmin hg hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 hkpe (by decide) (38) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 24 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so un ut yn hmin hg ie high.eq d2x0
    ·rcases splitMultiple53 h.hd (by decide) (16) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 25 ζ h.q.he.2 h.q.hv.1 h.b0 h.so un ut yn cm hg la high.eq d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 26 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so un ut yn hg la high.eq d1x0 d3x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 27 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ay hmin lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 28 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un yn hmin lm high.eq high.w2 d1x0 d2x0 d3x1 d3x2
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn hmin lm high.eq d0x0 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 30 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay hmin high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases splitMultiple53 hgap (by decide) (42) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 31 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases splitMultiple53 hkpe (by decide) (55) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay lm high.eq d0x0 d1x0 d2x0 d5x0 d6x0 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 12 h.q.he.2 lm high.w5 d0x0 d2x0 d3x1 d4x1 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 1 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d8x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 6 h.q.he.2 h.bi d0x0 d3x1 d5x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 2 ζ h.q.hc h.bi h.pay.pole.1 un ay hmin ie lm high.eq d0x0 d1x0 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 3 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d1x0 d2x0 d3x2 d4x0 d5x0
      ·rcases splitMultiple53 hgap (by decide) (42) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d5x0
       ·rcases splitMultiple53 hkpe (by decide) (55) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 7 h.q.hv.1 h.q.hv.2 ya ie lm high.w5 d1x0 d2x0 d4x0 d5x0 d6x0
        ·rcases splitMultiple53 h.hd (by decide) (16) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 17 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.w5 d2x0 d4x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d7x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 2 ζ h.q.hc h.bi h.pay.pole.1 un ay hmin ie lm high.eq d0x0 d1x0 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 3 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d1x0 d2x0 d3x2 d4x0 d5x0
      ·rcases splitMultiple53 hgap (by decide) (42) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d5x0
       ·rcases splitMultiple53 hkpe (by decide) (55) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 7 h.q.hv.1 h.q.hv.2 ya ie lm high.w5 d1x0 d2x0 d4x0 d5x0 d6x0
        ·rcases splitMultiple53 h.hd (by decide) (16) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 17 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.w5 d2x0 d4x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d7x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 6 ζ h.q.he.2 h.q.hi h.b0 h.so un ut yn hmin lm la high.eq d0x0 d2x0 d2x1
    ·rcases splitMultiple53 hb0 (by omega) (7) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 7 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so un ut yn cm hmin la high.eq d2x0 d3x0
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 8 ζ h.q.he.2 h.q.hi h.bi h.so un ay cm hmin lm high.eq d0x0 d2x0 d3x0 d4x0
      ·rcases splitMultiple53 htri (by decide) (0) with d5x0|d5x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 9 ζ h.q.he.2 h.so un yn cm hmin lm la high.eq d0x0 d2x0 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 10 ζ h.pay.pole.1 un yn cm hmin lm la high.eq high.w2 d0x0 d2x0 d3x0 d6x1 d6x2
        ·rcases step53 i (0) with d7x0|d7x0
         ·rcases splitMultiple53 hkpe (by decide) (128) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 8 h.q.hi h.q.hv.1 h.q.ha h.b0 hmin lm la d2x0 d3x0 d6x1 d8x0
          ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 11 ζ h.q.he.2 h.bi h.pay.pole.1 un yn lm high.eq d0x0 d2x0 d2x1 d5x0 d7x0 d8x0 d9x0
           ·rcases splitMultiple53 hkpe (by decide) (136) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 9 h.q.hi h.q.hv.1 h.q.ha h.b0 lm la d2x0 d3x0 d6x1 d9x0 d10x0
            ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 12 ζ h.q.he.2 h.bi h.pay.pole.1 un yn lm high.eq d0x0 d2x0 d2x1 d5x0 d7x0 d10x0 d11x0
             ·rcases splitMultiple53 hkpe (by decide) (144) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 10 h.q.hi h.q.hv.1 h.q.ha h.b0 lm la d2x0 d3x0 d6x1 d11x0 d12x0
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 13 ζ h.q.he.2 h.bi h.pay.pole.1 un yn lm high.eq d0x0 d2x0 d2x1 d5x0 d7x0 d12x0 d13x0
               ·rcases splitMultiple53 hkpe (by decide) (152) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 11 h.q.hi h.q.hv.1 h.q.ha h.b0 lm la d2x0 d3x0 d6x1 d13x0 d14x0
                ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 14 ζ h.q.he.2 h.bi h.pay.pole.1 un yn lm high.eq d0x0 d2x0 d2x1 d5x0 d7x0 d14x0 d15x0
                 ·rcases splitMultiple53 hkpe (by decide) (160) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 12 h.q.hi h.q.hv.1 h.q.ha h.b0 lm la d2x0 d3x0 d6x1 d15x0 d16x0
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 15 ζ h.q.he.2 h.bi h.pay.pole.1 un yn lm high.eq d0x0 d2x0 d2x1 d5x0 d7x0 d16x0 d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 16 ζ h.q.he.2 h.b0 h.pay.pole.1 un yn cm lm la high.eq d0x0 d2x0 d5x0 d7x0 d17x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 h.q.he.2 d0x0 d6x1 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 3 h.q.hv.1 ie lm high.eq d4x0 d6x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 3 h.q.hv.1 ie lm high.eq d4x0 d6x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 17 ζ h.q.he.2 h.q.hi h.bi un ut yn cm hmin high.eq d0x0 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 18 ζ h.bi h.so h.pay.pole.1 un ay cm hmin ie high.eq d0x0 d2x0 d3x0 d4x1 d4x2
      ·rcases splitMultiple53 hb0 (by omega) (8) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d4x1 d6x0
        ·rcases splitMultiple53 htri (by decide) (1) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 2 h.q.he.2 lm d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 19 ζ h.q.he.2 h.so h.pay.pole.1 un cm hmin lm high.eq d0x0 d2x0 d3x0 d4x1 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 20 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un cm hmin d2x0 d5x0 d6x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 21 ζ h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay cm hmin lm high.eq high.w5 d0x0 d2x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 22 ζ h.q.he.2 h.q.hi h.b0 h.so un ut ay cm hmin lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 23 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un yn hmin hg high.eq d0x0 d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn hmin high.eq high.w2 d0x0 d0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 25 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un ay hmin high.eq high.w2 d0x0 d0x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 26 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un ay cm hmin high.eq high.w2 d0x0 d0x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 27 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un yn cm hmin high.eq high.w2 d0x0 d0x1 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
