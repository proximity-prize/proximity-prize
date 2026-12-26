import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 167421866 (.sub (.v 0) (.v 1))) (.mul 83703824 (.v 1))) (.mul (-82177633) (.v 2))) (.mul 44207726 (.v 3))) (.mul 32196067 (.sub (.v 4) (.v 5)))) (.mul (-10743134) (.v 6))) (.mul (-43795930) (.sub (.v 7) (.v 5)))) (.mul (-1820428) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 11188665 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr6:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr7:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr8:FQ.R:=.le (.sub (.v 8) (.v 9)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr9:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr10:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 167421866 (.sub (.v 0) (.v 1))) (.mul 83703824 (.v 1))) (.mul (-82177633) (.v 2))) (.mul 44207726 (.v 3))) (.mul 32196067 (.sub (.v 4) (.v 5)))) (.mul (-10743134) (.v 6))) (.mul (-43795930) (.sub (.v 7) (.v 5)))) (.mul (-1820428) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 11188665 (.v 11))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr14:FQ.R:=.le (.k 64) (.v 12)
private noncomputable def fr15:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr16:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr17:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr18:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr19:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr21:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr22:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr23:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr24:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr25:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr26:FQ.R:=.le (.sub (.v 12) (.k 64)) (.v 11)
private noncomputable def fr27:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr28:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def fr29:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 2))
private noncomputable def fr30:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def fr31:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr32:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr33:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr34:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr35:FQ.R:=.eq (.v 12) (.k 64)
private noncomputable def fr36:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr37:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr38:FQ.R:=.eq (.v 12) (.mul 2 (.k 64))
private noncomputable def fr39:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fr40:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr41:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr42:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr43:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 64 (.k 2))
private noncomputable def fr44:FQ.R:=.eq (.v 7) (.mul 3 (.k 64))
private noncomputable def fr45:FQ.R:=.le (.mul 4 (.k 64)) (.v 7)
private noncomputable def fr46:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr47:FQ.R:=.le (.v 4) (.k 52)
private noncomputable def fr48:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 4)
private noncomputable def fr49:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr50:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr51:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr52:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr53:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr54:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr55:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr57:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr58:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr59:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr60:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr61:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr62:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr63:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr64:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr65:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr66:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr67:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr68:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr69:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr70:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr71:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr72:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr73:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr74:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fr75:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr76:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fr77:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 7 (.v 0))) (.mul 2 (.v 10)))
private noncomputable def fr78:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr79:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr80:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr81:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def fr82:FQ.R:=.le (.v 8) (.k 146)
private noncomputable def fr83:FQ.R:=.le (.v 5) (.k 87)
private noncomputable def fr84:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr85:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr86:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fr87:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr88:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 4)
private noncomputable def fr89:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 22))
private noncomputable def fr90:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr91:FQ.R:=.le (.v 8) (.k 7)
private noncomputable def fr92:FQ.R:=.le (.add (.k 7) (.k 1)) (.v 8)
private noncomputable def fr93:FQ.R:=.le (.v 3) (.k 54)
private noncomputable def fr94:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 3)
private noncomputable def fr95:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr96:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr97:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr98:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr99:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 13))
private noncomputable def fr100:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr101:FQ.R:=.le (.v 13) (.k 156)
private noncomputable def fr102:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr103:FQ.R:=.le (.v 7) (.k 87)
private noncomputable def fr104:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 4))
private noncomputable def fr105:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr106:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr107:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr108:FQ.R:=.le (.mul 2 (.add (.k 4) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr109:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 23))
private noncomputable def fr110:FQ.R:=.le (.mul 2 (.add (.k 23) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr111:FQ.R:=.le (.v 7) (.k 90)
private noncomputable def fr112:FQ.R:=.le (.add (.k 90) (.k 1)) (.v 5)
private noncomputable def fr113:FQ.R:=.le (.v 2) (.k 54)
private noncomputable def fr114:FQ.R:=.le (.v 8) (.mul 4 (.k 0))
private noncomputable def fr115:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 0)
private noncomputable def fr116:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 8)
private noncomputable def fr117:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr118:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 6)
private noncomputable def fr119:FQ.R:=.le (.v 13) (.k 122)
private noncomputable def fr120:FQ.R:=.le (.v 8) (.k 8)
private noncomputable def fr121:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr122:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr123:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr124:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 5)
private noncomputable def fr125:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def fr126:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def fr127:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def fr128:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr129:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 4))
private noncomputable def fr130:FQ.R:=.le (.v 9) (.k 122)
private noncomputable def fr131:FQ.R:=.le (.mul 2 (.add (.k 23) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr132:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 8)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr133:FQ.R:=.le (.v 9) (.k 126)
private noncomputable def fr134:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 2)
private noncomputable def fr135:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr136:FQ.R:=.le (.v 8) (.mul 4 (.k 1))
private noncomputable def fr137:FQ.R:=.le (.v 13) (.k 158)
private noncomputable def fr138:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr139:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr140:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 4)
private noncomputable def fr141:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def fr142:FQ.R:=.le (.v 13) (.k 119)
private noncomputable def fr143:FQ.R:=.le (.v 4) (.k 47)
private noncomputable def fr144:FQ.R:=.le (.v 9) (.k 119)
private noncomputable def fr145:FQ.R:=.le (.add (.k 47) (.k 1)) (.v 3)
private noncomputable def fr146:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr147:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 8)
private noncomputable def fr148:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr149:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr150:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr151:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 7 (.v 0))) (.mul 2 (.v 6)))
private noncomputable def fr152:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr153:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr154:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr155:FQ.R:=.le (.v 0) (.k 44)
private noncomputable def fr156:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr157:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def fr158:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr159:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr160:FQ.R:=.le (.v 5) (.mul 4 (.k 0))
private noncomputable def fr161:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr162:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 2))
private noncomputable def fr163:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr164:FQ.R:=.le (.v 4) (.k 46)
private noncomputable def fr165:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr166:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr167:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 4)
private noncomputable def fr168:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 5))
private noncomputable def fr169:FQ.R:=.le (.v 4) (.k 48)
private noncomputable def fr170:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 24))
private noncomputable def fr171:FQ.R:=.le (.add (.k 48) (.k 1)) (.v 4)
private noncomputable def fr172:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr173:FQ.R:=.le (.mul 2 (.add (.k 24) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr174:FQ.R:=.le (.v 4) (.k 50)
private noncomputable def fr175:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 4)
private noncomputable def fr176:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr177:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fr178:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr179:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr180:FQ.R:=.le (.v 3) (.mul 4 (.k 1))
private noncomputable def fr181:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 35 (.v 4))) (.k 25)) (.mul 21 (.v 0))) (.v 8)
private noncomputable def fr182:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 6)
private noncomputable def fr183:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 23))
private noncomputable def fr184:FQ.R:=.le (.v 8) (.k 374)
private noncomputable def fr185:FQ.R:=.le (.v 5) (.k 89)
private noncomputable def fr186:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fr187:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 23))
private noncomputable def fr188:FQ.R:=.le (.add (.k 48) (.k 1)) (.v 3)
private noncomputable def fr189:FQ.R:=.le (.mul 2 (.add (.k 23) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr190:FQ.R:=.le (.v 3) (.mul 4 (.k 2))
private noncomputable def fr191:FQ.R:=.le (.add (.mul 4 (.k 2)) (.k 4)) (.v 8)
private noncomputable def fr192:FQ.R:=.le (.v 8) (.mul 4 (.k 3))
private noncomputable def fr193:FQ.R:=.le (.add (.mul 4 (.k 3)) (.k 4)) (.v 8)
private noncomputable def fr194:FQ.R:=.le (.v 8) (.mul 4 (.k 4))
private noncomputable def fr195:FQ.R:=.le (.add (.mul 4 (.k 4)) (.k 4)) (.v 5)
private noncomputable def fr196:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 13)
private noncomputable def fr197:FQ.R:=.le (.v 13) (.k 390)
private noncomputable def fr198:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 4)
private noncomputable def fr199:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 10))
private noncomputable def fr200:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr201:FQ.R:=.le (.v 8) (.k 390)
private noncomputable def fr202:FQ.R:=.le (.v 6) (.mul 4 (.k 5))
private noncomputable def fr203:FQ.R:=.le (.add (.mul 4 (.k 5)) (.k 4)) (.v 8)
private noncomputable def fr204:FQ.R:=.le (.v 3) (.k 55)
private noncomputable def fr205:FQ.R:=.le (.add (.k 55) (.k 1)) (.v 3)
private noncomputable def fr206:FQ.R:=.le (.v 8) (.mul 4 (.k 5))
private noncomputable def fr207:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr208:FQ.R:=.eq (.v 12) (.mul 3 (.k 64))
private noncomputable def fr209:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def fr210:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr211:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 162612507 (.sub (.v 0) (.v 1))) (.mul 76298920 (.v 1))) (.mul (-84725426) (.v 2))) (.mul 39501868 (.v 3))) (.mul 28960655 (.sub (.v 4) (.v 5)))) (.mul (-9697482) (.v 6))) (.mul (-39264488) (.sub (.v 7) (.v 5)))) (.mul (-1566833) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 10067052 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr212:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr213:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 162612507 (.sub (.v 0) (.v 1))) (.mul 76298920 (.v 1))) (.mul (-84725426) (.v 2))) (.mul 39501868 (.v 3))) (.mul 28960655 (.sub (.v 4) (.v 5)))) (.mul (-9697482) (.v 6))) (.mul (-39264488) (.sub (.v 7) (.v 5)))) (.mul (-1566833) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 10067052 (.v 11))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr214:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr215:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def fr216:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr217:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr218:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 2)
private noncomputable def fr219:FQ.R:=.le (.v 8) (.k 156)
private noncomputable def fr220:FQ.R:=.le (.v 6) (.k 4)
private noncomputable def fr221:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 5)
private noncomputable def fr222:FQ.R:=.le (.v 8) (.k 4)
private noncomputable def fr223:FQ.R:=.le (.v 5) (.k 4)
private noncomputable def fr224:FQ.R:=.le (.v 13) (.k 126)
private noncomputable def fr225:FQ.R:=.le (.v 6) (.mul 4 (.k 1))
private noncomputable def fr226:FQ.R:=.le (.v 8) (.k 158)
private noncomputable def fr227:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35060363 (.sub (.v 0) (.v 1))) (.mul 2529007 (.v 1))) (.mul (-30540468) (.v 2))) (.mul 8704920 (.v 3))) (.mul 6565914 (.sub (.v 4) (.v 5)))) (.mul (-15270234) (.v 6))) (.mul (-8671810) (.sub (.v 7) (.v 5)))) (.mul 1053123 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 2033175 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr228:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr229:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr230:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr231:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr232:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr233:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr234:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr235:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr236:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr237:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr238:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr239:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr240:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fr241:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr242:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr243:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def fr244:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def fr245:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def fr246:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr247:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr248:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr249:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr250:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr251:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr252:FQ.R:=.le (.k 64) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr253:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr254:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr255:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35060363 (.sub (.v 0) (.v 1))) (.mul 2529007 (.v 1))) (.mul (-30540468) (.v 2))) (.mul 8704920 (.v 3))) (.mul 6565914 (.sub (.v 4) (.v 5)))) (.mul (-15270234) (.v 6))) (.mul (-8671810) (.sub (.v 7) (.v 5)))) (.mul 1053123 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 2033175 (.v 11))) (.mul 13132240 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 26858 (.v 12))) (.k 0)
private noncomputable def fr256:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr257:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.neg (.k 1)))
private noncomputable def fr258:FQ.R:=.le (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.mul 6 (.v 0))) (.mul 4 (.v 2))
private noncomputable def fr259:FQ.R:=.le (.v 4) (.v 3)
private noncomputable def fr260:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr261:FQ.R:=.le (.v 2) (.neg (.k 1))
private noncomputable def fr262:FQ.R:=.le (.mul 64 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr263:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr264:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr265:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr266:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 64 (.k 0))
private noncomputable def fr267:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 6)
private noncomputable def fr268:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 0))
private noncomputable def fr269:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 0))
private noncomputable def fr270:FQ.R:=.le (.v 4) (.add (.v 3) (.v 0))
private noncomputable def fr271:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def fr272:FQ.R:=.le (.mul 64 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fr273:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr274:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def fr275:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr276:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 64 (.k 0))
private noncomputable def fr277:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr278:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr279:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr280:FQ.R:=.le (.mul 64 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr281:FQ.R:=.le (.v 2) (.k 3)
private noncomputable def fr282:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fr283:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1))
private noncomputable def fr284:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr285:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def fr286:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def fr287:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 2))
private noncomputable def fr288:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr289:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr290:FQ.R:=.le (.v 7) (.k 77)
private noncomputable def fr291:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 64 (.k 2))
private noncomputable def fr292:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 6)
private noncomputable def fr293:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 25))
private noncomputable def fr294:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr295:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr296:FQ.R:=.eq (.v 5) (.mul 3 (.k 64))
private noncomputable def fr297:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 63))
private noncomputable def fr298:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr299:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def fr300:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 7))
private noncomputable def fr301:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def fr302:FQ.R:=.le (.mul 64 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr303:FQ.R:=.le (.v 3) (.k 127)
private noncomputable def fr304:FQ.R:=.le (.add (.k 127) (.k 1)) (.v 3)
private noncomputable def fr305:FQ.R:=.le (.k 64) (.v 8)
private noncomputable def fr306:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr307:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr308:FQ.R:=.le (.v 6) (.k 85)
private noncomputable def fr309:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def fr310:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 4)
private noncomputable def fr311:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr312:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def fr313:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr314:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr315:FQ.R:=.le (.v 3) (.k 43)
private noncomputable def fr316:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr317:FQ.R:=.le (.v 2) (.k 43)
private noncomputable def fr318:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr319:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 6)
private noncomputable def fr320:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 3)
private noncomputable def fr321:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr322:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 3)
private noncomputable def fr323:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 0)
private noncomputable def fr324:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 22))
private noncomputable def fr325:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 64 (.k 2))
private noncomputable def fr326:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def fr327:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr328:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr329:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr330:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr331:FQ.R:=.le (.v 2) (.k 52)
private noncomputable def fr332:FQ.R:=.le (.v 8) (.k 375)
private noncomputable def fr333:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 2)
private noncomputable def fr334:FQ.R:=.le (.v 5) (.k 88)
private noncomputable def fr335:FQ.R:=.le (.v 13) (.k 377)
private noncomputable def fr336:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr337:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5))) (.mul 35 (.v 5))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr338:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def fr339:FQ.R:=.le (.v 6) (.k 88)
private noncomputable def fr340:FQ.R:=.le (.v 9) (.k 377)
private noncomputable def fr341:FQ.R:=.le (.v 7) (.k 88)
private noncomputable def fr342:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 7)
private noncomputable def fr343:FQ.R:=.le (.v 7) (.k 257)
private noncomputable def fr344:FQ.R:=.eq (.v 6) (.mul 3 (.k 64))
private noncomputable def fr345:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 4)
private noncomputable def fr346:FQ.R:=.le (.v 2) (.k 129)
private noncomputable def fr347:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr348:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 0)
private noncomputable def fr349:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 64))
private noncomputable def fr350:FQ.R:=.le (.mul 2 (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr351:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr352:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr353:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 64))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr60,fr61],[1,1]⟩,⟨[fr115,fr74],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr73,fr74,fr75],[1,1,1]⟩,⟨[fr155,fr96,fr156],[1,1,1]⟩,⟨[fr73,fr217,fr75],[1,1,1]⟩,⟨[fr236,fr67,fr237],[1,1,1]⟩,⟨[fr313,fr61,fr237],[1,1,1]⟩,⟨[fr347,fr348,fr349],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr3,fr67,fr135,fr19],[2,1,1,3]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr84,fr6,fr19,fr95,fr96],[3,2,1,1,2]⟩,⟨[fr241,fr275,fr276,fr234,fr245],[2,1,1,3,2]⟩,⟨[fr241,fr322,fr323,fr324,fr325],[2,2,2,2,1]⟩]
private theorem frk3:FQ.allOk 4 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr32,fr176,fr177,fr178,fr179,fr180],[4,1,2,1,3,2]⟩,⟨[fr32,fr176,fr177,fr178,fr189,fr190],[4,1,2,1,3,2]⟩,⟨[fr241,fr242,fr243,fr244,fr245],[1,2,2,1,1]⟩,⟨[fr32,fr152,fr270,fr271,fr272],[2,2,2,2,1]⟩,⟨[fr152,fr270,fr271,fr277,fr272],[2,2,2,(-2),1]⟩,⟨[fr152,fr270,fr281,fr277,fr272],[2,2,2,(-2),1]⟩]
private theorem frk4:FQ.allOk 5 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr84,fr85,fr86,fr67,fr87,fr88,fr89],[19,2,8,5,5,10,8]⟩,⟨[fr84,fr85,fr86,fr67,fr87,fr89,fr88],[19,2,8,5,5,8,10]⟩,⟨[fr84,fr138,fr139,fr67,fr87,fr140,fr141],[7,8,2,3,3,6,12]⟩,⟨[fr32,fr152,fr138,fr148,fr139,fr141,fr140],[3,2,4,1,1,6,3]⟩,⟨[fr84,fr32,fr152,fr85,fr86,fr109,fr186],[2,5,5,1,4,4,5]⟩,⟨[fr32,fr258,fr259,fr165,fr260,fr261,fr262],[12,2,12,12,10,22,7]⟩,⟨[fr84,fr32,fr152,fr5,fr138,fr139,fr294],[5,3,3,3,4,1,6]⟩,⟨[fr84,fr32,fr152,fr5,fr139,fr296,fr297],[5,3,3,3,1,(-4),6]⟩,⟨[fr84,fr138,fr139,fr67,fr87,fr250,fr154],[19,8,2,3,3,6,12]⟩]
private theorem frk5:FQ.allOk 6 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr62,fr97,fr65,fr98,fr67,fr68,fr81,fr69],[11,2,5,8,5,5,2,10]⟩,⟨[fr62,fr97,fr65,fr98,fr67,fr68,fr112,fr113],[11,2,4,8,5,5,2,8]⟩,⟨[fr84,fr121,fr122,fr123,fr67,fr87,fr124,fr109],[29,12,(-10),2,5,5,10,18]⟩,⟨[fr32,fr152,fr121,fr148,fr153,fr122,fr150,fr154],[6,4,2,2,2,3,3,3]⟩,⟨[fr32,fr152,fr157,fr121,fr148,fr158,fr141,fr159],[3,2,3,4,1,1,6,3]⟩,⟨[fr32,fr148,fr153,fr122,fr150,fr160],[3,3,1,2,2,1]⟩,⟨[fr32,fr152,fr165,fr97,fr65,fr98,fr166,fr69],[10,4,6,2,5,8,2,10]⟩,⟨[fr32,fr152,fr165,fr97,fr65,fr98,fr188,fr69],[10,6,4,2,5,8,2,10]⟩,⟨[fr32,fr152,fr165,fr97,fr65,fr98,fr131,fr69],[10,4,6,2,5,8,2,10]⟩,⟨[fr32,fr152,fr121,fr148,fr122,fr123,fr195,fr69],[5,3,6,2,(-5),1,5,9]⟩,⟨[fr84,fr121,fr122,fr123,fr67,fr87,fr89,fr221],[29,12,(-10),2,5,5,18,10]⟩,⟨[fr84,fr122,fr123,fr98,fr67,fr87,fr223,fr88],[11,8,2,24,5,5,8,18]⟩,⟨[fr62,fr97,fr65,fr98,fr67,fr68,fr131,fr113],[9,2,5,8,5,5,2,10]⟩,⟨[fr260,fr4,fr25,fr32,fr265,fr266,fr267,fr268],[2,7,3,1,1,1,3,2]⟩,⟨[fr260,fr4,fr25,fr32,fr265,fr291,fr292,fr293],[2,7,3,1,1,1,3,2]⟩,⟨[fr84,fr153,fr122,fr67,fr87,fr310,fr98,fr260],[7,2,12,3,3,12,16,6]⟩,⟨[fr32,fr152,fr97,fr68,fr98,fr316,fr317,fr65],[4,6,2,2,8,2,10,5]⟩,⟨[fr84,fr32,fr152,fr157,fr121,fr158,fr330,fr154],[5,3,3,3,4,1,3,6]⟩,⟨[fr32,fr152,fr165,fr97,fr65,fr98,fr316,fr331],[10,4,6,2,5,8,2,10]⟩,⟨[fr32,fr152,fr148,fr153,fr122,fr344,fr345,fr346],[3,2,1,1,3,2,3,3]⟩,⟨[fr84,fr152,fr122,fr351,fr277,fr352,fr344,fr353],[3,1,(-1),1,(-5),(-1),(-2),3]⟩]
private theorem frk6:FQ.allOk 7 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr4,fr25,fr2,fr32,fr40,fr41,fr42,fr43,fr44],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[fr4,fr25,fr2,fr32,fr40,fr41,fr42,fr43,fr45],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[fr62,fr63,fr64,fr65,fr66,fr67,fr68,fr69],[7,2,6,3,4,3,3,6]⟩,⟨[fr84,fr105,fr79,fr106,fr107,fr67,fr87,fr108,fr109],[29,10,12,(-10),2,5,5,10,18]⟩,⟨[fr62,fr64,fr117,fr65,fr66,fr67,fr68,fr118,fr69],[22,(-2),4,9,12,10,10,2,18]⟩,⟨[fr32,fr79,fr148,fr106,fr149,fr150,fr141,fr151,fr16],[14,2,14,(-5),4,5,3,2,9]⟩,⟨[fr84,fr32,fr152,fr105,fr79,fr106,fr107,fr89,fr163],[7,5,5,5,6,(-5),1,9,5]⟩,⟨[fr32,fr326,fr148,fr327,fr106,fr150,fr328],[3,1,3,1,2,2,1]⟩]
private theorem frk7:FQ.allOk 8 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr62,fr79,fr64,fr65,fr67,fr68,fr80,fr81,fr82,fr83],[43,20,(-10),20,21,1,1,30,2,70]⟩,⟨[fr32,fr79,fr165,fr64,fr65,fr181,fr182,fr183,fr184,fr185],[21,118,21,(-59),20,1,64,19,1,119]⟩,⟨[fr5,fr32,fr165,fr64,fr65,fr66,fr181,fr201,fr72,fr202],[19,21,21,60,20,120,1,1,100,55]⟩,⟨[fr62,fr64,fr66,fr67,fr68,fr80,fr81,fr218,fr219,fr220],[43,20,40,21,1,1,20,40,2,30]⟩,⟨[fr62,fr64,fr66,fr67,fr68,fr80,fr218,fr225,fr226,fr81],[43,20,40,21,1,1,40,30,2,20]⟩,⟨[fr260,fr3,fr4,fr32,fr265,fr305,fr306,fr307,fr308,fr291],[4,1,2,1,1,4,(-2),2,1,1]⟩,⟨[fr260,fr4,fr32,fr265,fr305,fr306,fr314,fr307,fr315,fr291],[7,5,2,2,4,(-2),1,2,2,1]⟩,⟨[fr260,fr3,fr32,fr265,fr318,fr307,fr319,fr320,fr321,fr291],[8,5,1,1,4,4,5,6,4,4]⟩,⟨[fr32,fr165,fr63,fr64,fr117,fr181,fr65,fr66,fr332,fr233],[228,228,5,30,30,3,60,160,3,43]⟩,⟨[fr32,fr165,fr64,fr181,fr66,fr316,fr333,fr334,fr332,fr235],[21,21,5,1,10,5,40,15,1,24]⟩]
private theorem frk8:FQ.allOk 9 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr3,fr125,fr126,fr65,fr127,fr67,fr68,fr128,fr129,fr130,fr131],[38,70,60,20,120,40,20,1,70,2,100]⟩,⟨[fr62,fr125,fr126,fr132,fr127,fr67,fr68,fr128,fr129,fr133,fr134],[497,170,80,20,240,239,59,9,170,18,360]⟩,⟨[fr62,fr125,fr126,fr65,fr127,fr67,fr68,fr128,fr144,fr129,fr145],[43,70,60,20,120,21,1,1,2,70,100]⟩,⟨[fr4,fr6,fr336,fr306,fr337,fr127,fr338,fr339,fr102,fr340,fr96],[40,19,40,5,1,10,40,15,5,1,19]⟩]
private theorem frk9:FQ.allOk 10 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11],[1,11188665,10948933,14163175,49621953,6863144,61614179,22103863,1820428,10007959007,4996359144,21692067]⟩,⟨[fr211,fr1,fr3,fr4,fr6,fr7,fr8,fr9,fr10,fr212,fr11,fr15],[1,10067052,14149832,13673274,66562653,19750934,1566833,10019797037,4996866334,6313435,3384047,16129507]⟩,⟨[fr227,fr1,fr4,fr6,fr7,fr13,fr228,fr229,fr212,fr11,fr230,fr54],[1,2033175,4212742,27581915,4949441,2843370,1053123,9898282,175,2528407,1193962,5002106246]⟩,⟨[fr227,fr1,fr2,fr4,fr5,fr7,fr20,fr10,fr33,fr229,fr230,fr231,fr232],[1,2033175,47263471,162118661,32531706,32531356,5002106071,175,1053123,62533705,(-25965792),1053123,81270461]⟩,⟨[fr227,fr1,fr3,fr6,fr20,fr9,fr228,fr212,fr230,fr233,fr234],[1,2033175,2529007,32531356,5002106246,30540118,1053123,15270234,8671810,17376130,17376730]⟩,⟨[fr227,fr1,fr6,fr20,fr9,fr33,fr212,fr11,fr230,fr231,fr235,fr30],[1,2033175,32531356,5002106246,25482104,14847723,12741227,2529007,(-23552643),14847723,14848323,13794600]⟩,⟨[fr227,fr1,fr25,fr6,fr7,fr20,fr10,fr33,fr230,fr231,fr46,fr149,fr238],[6,12199050,50964908,162118661,33069475,30012636426,1050,5051955,8857475,5051955,1266783,61083395,30538009]⟩,⟨[fr227,fr1,fr4,fr6,fr20,fr10,fr33,fr229,fr11,fr230,fr231,fr46,fr146],[1,2033175,15901871,32531356,5002106071,175,1052948,13794775,16323782,(-9757868),1052948,175,14848323]⟩,⟨[fr227,fr1,fr4,fr6,fr7,fr20,fr10,fr33,fr229,fr230,fr239,fr240,fr16],[2,4066350,40656496,47263471,17799241,10004212142,350,2106246,30540468,30931769,33493636,17799941,20750509]⟩,⟨[fr227,fr1,fr6,fr20,fr10,fr33,fr246,fr230,fr240,fr18,fr19,fr238,fr49],[2,4066350,65062712,10004212142,350,22325171,2529007,(-7510558),9898082,9899282,61080936,30540468,20218925]⟩,⟨[fr227,fr1,fr17,fr6,fr7,fr20,fr10,fr229,fr230,fr18,fr19,fr50],[1,2033175,13587449,30425460,2105896,5002106071,175,1682785,6565914,11059042,20434099,1053123]⟩,⟨[fr227,fr1,fr25,fr6,fr20,fr228,fr247,fr22,fr248,fr249,fr250,fr251],[1,2033175,6175913,32531356,5002106246,1053123,8704920,6954715,350,15270234,6565914,8671810]⟩,⟨[fr227,fr1,fr2,fr4,fr25,fr6,fr9,fr10,fr228,fr33,fr11,fr246,fr252],[1,2033175,600,14848923,14847723,32531356,10004212142,5002106246,175,1052948,15270834,1052948,4352460]⟩,⟨[fr227,fr1,fr17,fr4,fr6,fr7,fr9,fr10,fr228,fr229,fr253,fr254],[3,6099525,7585221,16110997,80217338,17376730,30012636426,15006318738,3159369,38225481,11059042,9848871]⟩]
private theorem frk10:FQ.allOk 12 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr12,fr1,fr4,fr5,fr6,fr7,fr8,fr13,fr9,fr10,fr14,fr15,fr16],[1,11188665,62890519,10283235,47451004,36267038,1820428,10743084,10007959007,4996359144,50,7528892,28326350]⟩,⟨[fr12,fr1,fr17,fr3,fr6,fr7,fr8,fr9,fr10,fr14,fr15,fr18,fr19],[1,11188665,10743084,21026319,68477323,15240719,1820428,10007959007,4996359144,50,28555211,13726288,21214757]⟩,⟨[fr12,fr1,fr17,fr3,fr6,fr7,fr20,fr9,fr21,fr14,fr15,fr22,fr23,fr24],[1,11188665,10743084,17804031,61614179,22103863,4996359144,15240719,1820428,50,21692067,(-6237819),1820428,10504000]⟩,⟨[fr12,fr17,fr4,fr25,fr7,fr9,fr10,fr26,fr14,fr27,fr28,fr29,fr30,fr31],[2,40400280,183402180,4314050,4285614,20015918014,9992718288,22377330,185527900,81575235,(-81575235),41653123,3640856,100489347]⟩,⟨[fr12,fr1,fr2,fr4,fr32,fr6,fr7,fr9,fr10,fr33,fr28,fr30,fr34,fr35],[1,11188665,43145050,6237819,39496098,101110277,22103863,10007959007,4996359144,21692067,21692067,23512495,53888134,43384084]⟩,⟨[fr12,fr4,fr25,fr7,fr9,fr10,fr36,fr27,fr37,fr28,fr29,fr30,fr38,fr39],[1,192190437,22357165,35639256,10007959007,4996359144,13296309,24039393,66992898,(-24039393),37574786,1820428,(-59267501),(-11188665)]⟩,⟨[fr12,fr17,fr4,fr6,fr7,fr9,fr10,fr21,fr26,fr14,fr28,fr29,fr46,fr47],[1,10743084,85230015,41866130,41851912,10007959007,4996359144,37552080,11188665,86292875,(-37552080),19748049,35731652,44852111]⟩,⟨[fr12,fr17,fr4,fr32,fr6,fr7,fr9,fr10,fr26,fr14,fr29,fr48,fr49],[1,10743084,35160575,25034720,79418210,29334552,10007959007,4996359144,11188665,11188715,7230689,17734689,1820428]⟩,⟨[fr12,fr17,fr3,fr4,fr6,fr7,fr9,fr10,fr21,fr26,fr14,fr28,fr29,fr50],[5,53715420,89704222,246741631,254182761,164407449,50039795035,24981795720,53204067,55943325,162351709,(-53204067),53888134,44101927]⟩,⟨[fr12,fr1,fr2,fr6,fr9,fr21,fr36,fr51,fr28,fr52,fr53,fr35,fr19,fr54],[1,11188665,18158257,83718042,15240719,1820428,6120260,4540163,11800061,15240719,22103863,66402296,76057373,4996359144]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr51,fr28,fr55,fr53,fr35,fr19,fr56,fr30,fr57],[4,44754660,334872168,19985436576,60962876,106046771,326739977,16674983,88415452,229292670,262010600,8599664,7281712,54474771]⟩,⟨[fr12,fr1,fr2,fr3,fr6,fr20,fr9,fr33,fr28,fr53,fr35,fr19,fr30,fr58],[1,11188665,153664365,83703824,83718042,4996359144,15240719,88003656,88003656,22103863,176007262,82177633,89824084,164407449]⟩,⟨[fr12,fr1,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr56,fr59,fr46],[3,33565995,120020338,251154126,14989077432,45722157,64803930,99603519,66311589,199206888,180987332,98861882,65545567,59342646]⟩,⟨[fr12,fr1,fr3,fr6,fr20,fr9,fr51,fr28,fr35,fr19,fr70,fr71,fr30,fr72],[18,201395970,845807845,1506924756,89934464592,274332942,227975991,788326740,664748616,1490730887,11533493,104398767,32767704,795739068]⟩,⟨[fr12,fr1,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr70,fr76,fr59],[3,33565995,120020338,251154126,14989077432,45722157,5461284,99603519,66311589,199206888,180987332,98861882,59342646,164407449]⟩,⟨[fr12,fr1,fr3,fr6,fr20,fr9,fr21,fr51,fr28,fr35,fr19,fr77,fr78,fr72],[5,55943325,163663118,418590210,24955021508,76203595,9102140,53715420,152044120,142774734,410888165,13387106,62816489,221038630]⟩,⟨[fr12,fr1,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr70,fr90,fr91],[1,11188665,186146734,83718042,4996359144,15240719,1820428,88003656,22103863,176007262,133399088,51221455,164407449,89824084]⟩,⟨[fr12,fr1,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr77,fr92,fr67,fr93],[28,313282620,138773542784,426740132,50971984,(-193931818),150403176,1071540571,2462774164,2300973724,562256624,142959834,2344105176,905264814]⟩,⟨[fr12,fr1,fr3,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr77,fr67,fr94],[2,22377330,142959834,9953241580,30481438,3640856,(-3640856),10743084,30587237,114643940,164355266,19738354,167436084,27240978]⟩,⟨[fr12,fr1,fr17,fr3,fr20,fr9,fr21,fr14,fr28,fr53,fr19,fr102,fr67,fr103],[1,11188665,10743084,167421866,4996359144,15240719,1820428,3640906,(-1820428),22103863,82177633,74583365,83718042,89824084]⟩,⟨[fr12,fr1,fr3,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr70,fr67,fr90,fr91],[1,11188665,269864776,4996359144,15240719,1820428,88003656,22103863,176007262,133399088,51221455,83718042,164407449,89824084]⟩,⟨[fr12,fr1,fr20,fr9,fr28,fr52,fr53,fr35,fr19,fr77,fr104,fr67,fr92,fr93],[28,313282620,138773542784,426740132,(-193931818),150403176,1071540571,2462774164,2300973724,562256624,50971984,2344105176,193931818,905264814]⟩,⟨[fr12,fr1,fr3,fr20,fr9,fr33,fr28,fr52,fr35,fr19,fr77,fr104,fr67,fr94],[9,100697985,1071540571,44911936058,137166471,14203385,14203385,48343878,332374308,739598697,27648119,30587237,753462378,397869534]⟩,⟨[fr12,fr1,fr3,fr6,fr20,fr9,fr21,fr14,fr28,fr53,fr19,fr70,fr110,fr111],[3,33565995,378792034,251154126,14989077432,45722157,5461284,10922718,(-5461284),66311589,310373180,63840281,223750095,269472252]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr70,fr77,fr94],[2,22377330,167436084,9967927330,30481438,3640856,(-3640856),18085959,30587237,114643940,169250516,4895250,12395479,27240978]⟩,⟨[fr12,fr1,fr3,fr6,fr20,fr9,fr21,fr51,fr28,fr53,fr35,fr19,fr70,fr114],[6,67131990,75633227,502308252,29978154864,91444314,10922568,164407449,528021936,132623178,398413776,526382113,33316315,45722157]⟩,⟨[fr12,fr1,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr70,fr116,fr59],[3,33565995,120020338,251154126,14989077432,45722157,5461284,99603519,66311589,199206888,180987332,98861882,59342646,164407449]⟩,⟨[fr12,fr1,fr17,fr3,fr20,fr9,fr21,fr14,fr28,fr19,fr116,fr72,fr67,fr103],[1,11188665,10743084,167421866,4996359144,15240719,1820428,64392184,(-32196067),82177633,30375639,44207726,83718042,75991997]⟩,⟨[fr12,fr1,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr77,fr67,fr90,fr93],[16,179018640,79197053138,243851504,29126848,(-29126848),14464755,602097481,1488990856,1314842128,372346583,1339488672,142959834,496871346]⟩,⟨[fr12,fr1,fr17,fr3,fr20,fr9,fr33,fr28,fr35,fr19,fr77,fr104,fr67,fr94],[9,100697985,96687756,974852815,44815248302,137166471,14203385,14203385,332374308,739598697,75991997,30587237,753462378,397869534]⟩,⟨[fr12,fr1,fr17,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr136,fr102],[1,11188665,10743084,83703824,83718042,4996359144,15240719,1820428,88003656,22103863,176007262,82177633,89824084,164407449]⟩,⟨[fr12,fr1,fr3,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr146,fr67,fr110],[5,55943325,387988910,24981795720,76203595,9102140,(-9102140),89824084,110519315,341091806,410888165,139553237,418590210,13620489]⟩]
private theorem frk11:FQ.allOk 13 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr12,fr1,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr147,fr146,fr67,fr93],[20,223773300,99927182880,304814380,36408560,(-218845102),669687464,1126836809,2241058652,1643552660,182436542,1124513248,1674360840,1369519098]⟩,⟨[fr12,fr1,fr3,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr146,fr67,fr94],[2,22377330,182436542,9992718288,30481438,3640856,(-3640856),30481438,30587237,114643940,164355266,39476708,167436084,27240978]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr33,fr28,fr53,fr35,fr19,fr161,fr100,fr102,fr162],[1,11188665,83718042,4996359144,15240719,88003656,88003656,22103863,176007262,40325721,41851912,114812652,279220101,89824084]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr90,fr77,fr164],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,263964888,89824084,250344399]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr77,fr167,fr149],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,89824084,13620489,263964888]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr52,fr35,fr19,fr161,fr72,fr168,fr169,fr146],[1,11188665,83718042,4996359144,15240719,8759186,35036694,62223686,19953947,44207726,1820428,2840677,66637129]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr33,fr28,fr53,fr35,fr19,fr161,fr170,fr168,fr171],[1,11188665,83718042,4996359144,15240719,88003656,88003656,22103863,176007262,40325721,41851912,114812652,89824084,279220101]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr28,fr52,fr35,fr19,fr161,fr72,fr170,fr172],[29,324471285,2427823218,144894415176,441980851,637964520,(-637964520),381609298,250506702,2123469154,259682203,1282024054,1230715769,585172108]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr77,fr173,fr174],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,89824084,263964888,250344399]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr77,fr175,fr149],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,89824084,13620489,263964888]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr161,fr72,fr146],[2,22377330,167436084,9992718288,30481438,3640856,(-3640856),30481438,30587237,114643940,156855037,7500229,27240978,61977395]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr28,fr52,fr35,fr19,fr161,fr147,fr187,fr72],[29,324471285,2427823218,144894415176,441980851,52792412,(-637964520),381609298,250506702,2123469154,259682203,585172108,1230715769,1282024054]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr110,fr77,fr169],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,263964888,89824084,250344399]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr77,fr171,fr149],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,89824084,13620489,263964888]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr161,fr146,fr72],[2,22377330,167436084,9992718288,30481438,3640856,(-3640856),30481438,30587237,114643940,156855037,7500229,61977395,27240978]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr28,fr52,fr35,fr19,fr161,fr191,fr170,fr72],[29,324471285,2427823218,144894415176,441980851,52792412,(-637964520),381609298,250506702,2123469154,259682203,585172108,1230715769,1282024054]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr173,fr77,fr174],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,263964888,89824084,250344399]⟩,⟨[fr12,fr1,fr25,fr6,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr175,fr146],[5,55943325,30601300,418590210,24981795720,76203595,9102140,(-9102140),89824084,110519315,341091806,380286865,13620489,125932748]⟩,⟨[fr12,fr1,fr2,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr173,fr192],[1,11188665,153664365,83703824,83718042,4996359144,15240719,1820428,88003656,22103863,176007262,82177633,164407449,89824084]⟩,⟨[fr12,fr1,fr25,fr6,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr193,fr31],[7,78320655,182395057,586026294,34974514008,106685033,12742996,(-152296233),153664365,154727041,310064644,392848374,139553237,232127142]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr34,fr77,fr47],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,263964888,89824084,250344399]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr77,fr48,fr149],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,89824084,13620489,263964888]⟩,⟨[fr12,fr1,fr25,fr6,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr48,fr146],[5,55943325,30601300,418590210,24981795720,76203595,9102140,(-9102140),89824084,110519315,341091806,380286865,13620489,125932748]⟩,⟨[fr12,fr1,fr2,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr34,fr194],[1,11188665,153664365,83703824,83718042,4996359144,15240719,1820428,88003656,22103863,176007262,82177633,164407449,89824084]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr52,fr53,fr35,fr19,fr77,fr200],[12,134263980,1004616504,59847360186,182888628,40005788,200553314,(-40005788),164735161,265246356,796827552,785578282,54474771,18160652]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr52,fr53,fr35,fr19,fr203,fr204],[12,134263980,1004616504,59956309728,182888628,21845136,454768912,(-76322302),291842960,428670669,1014726636,531362684,54477166,326848626]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr33,fr28,fr52,fr53,fr35,fr19,fr198,fr77,fr199],[7,78320655,586026294,34860821780,106685033,143791052,143791052,37600794,154727041,665369386,575243431,300829971,56846114,156534048]⟩,⟨[fr12,fr1,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr161,fr198,fr206],[1,11188665,76541768,83718042,4996359144,15240719,1820428,88003656,22103863,176007262,78596605,3581028,164407449,89824084]⟩,⟨[fr12,fr1,fr2,fr3,fr6,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr205],[2,22377330,39476708,15000458,167436084,9992718288,30481438,3640856,(-3640856),30481438,30587237,114643940,164355266,27240978]⟩,⟨[fr12,fr1,fr17,fr3,fr6,fr20,fr9,fr21,fr28,fr55,fr53,fr35,fr22,fr23],[1,11188665,10743084,28901341,83718042,4996359144,15240719,1820428,33201173,54802483,22103863,66402296,(-137032299),35021601]⟩,⟨[fr12,fr4,fr207,fr32,fr6,fr7,fr9,fr10,fr21,fr51,fr27,fr28,fr38,fr39],[3,18713457,5009531,37656093,217213445,61026404,30023877021,14989077432,5461284,26944067,5285185,65076201,(-11190011),(-33565995)]⟩,⟨[fr12,fr4,fr207,fr32,fr6,fr7,fr9,fr10,fr21,fr51,fr27,fr28,fr208,fr209],[3,18713457,5009531,37656093,217213445,61026404,30023877021,14989077432,5461284,26944067,5285185,65076201,(-1346),11188665]⟩]
private theorem frk12:FQ.allOk 13 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr12,fr3,fr4,fr6,fr7,fr9,fr10,fr21,fr26,fr51,fr27,fr28,fr55,fr210],[6,80321717,77503162,354105173,117043277,60047754042,29978154864,10922568,44751968,48878603,15579901,120133340,10019062,22380022]⟩,⟨[fr213,fr1,fr4,fr5,fr6,fr7,fr8,fr13,fr9,fr10,fr14,fr15,fr16],[1,10067052,50877638,10765835,52412821,33900766,1566833,9697432,10007170167,4996866334,50,5363722,28299664]⟩,⟨[fr213,fr1,fr17,fr3,fr6,fr7,fr8,fr9,fr10,fr14,fr15,fr19,fr18],[1,10067052,9697432,20463267,72876088,13437499,1566833,10007170167,4996866334,50,25826989,30975430,12626870]⟩,⟨[fr213,fr1,fr17,fr3,fr6,fr20,fr9,fr14,fr22,fr24,fr214,fr30,fr215],[1,10067052,9697432,76298920,86313587,4996866334,13437499,50,84725426,28960655,39264488,1566833,39027108]⟩,⟨[fr213,fr1,fr17,fr3,fr6,fr7,fr20,fr9,fr14,fr15,fr22,fr30,fr216],[1,10067052,9697432,26730599,76009754,10303833,4996866334,13437499,50,28960655,43510094,1566833,18894202]⟩,⟨[fr213,fr17,fr4,fr25,fr6,fr9,fr10,fr26,fr14,fr27,fr28,fr29,fr30,fr31],[1,20001265,75274722,2467436,7547231,10007170167,4996866334,10067052,88833458,39383178,(-39383178),19632244,1566833,49687011]⟩,⟨[fr213,fr1,fr2,fr32,fr6,fr7,fr9,fr10,fr33,fr36,fr28,fr30,fr34,fr35],[1,10067052,33055087,42518742,109081395,19750934,10007170167,4996866334,19513554,5721690,19513554,21080387,48474209,39027058]⟩,⟨[fr213,fr4,fr25,fr7,fr9,fr10,fr36,fr27,fr37,fr28,fr29,fr30,fr38,fr39],[3,614513004,90047796,106921253,30021510501,14990599002,46917458,76009754,236484199,(-76009754),123678205,4700499,(-182220814),(-30201156)]⟩,⟨[fr213,fr17,fr4,fr6,fr7,fr9,fr10,fr21,fr26,fr14,fr28,fr29,fr46,fr47],[1,9697432,67872414,48164127,38149460,10007170167,4996866334,35682024,10067052,81431150,(-35682024),18398526,34115191,43518421]⟩,⟨[fr213,fr17,fr3,fr4,fr6,fr7,fr9,fr10,fr26,fr14,fr29,fr48,fr49],[1,9697432,23788016,20296382,60058135,26255452,10007170167,4996866334,10067052,10067102,6504518,15951619,1566833]⟩,⟨[fr213,fr17,fr3,fr4,fr6,fr7,fr9,fr10,fr21,fr26,fr14,fr28,fr29,fr50],[5,48487160,87036842,165288386,284339056,147228879,50035850835,24984331670,47854857,50335260,146045224,(-47854857),48474209,40020692]⟩,⟨[fr213,fr1,fr2,fr6,fr9,fr21,fr36,fr51,fr28,fr52,fr53,fr35,fr19,fr54],[1,10067052,17525195,86313587,13437499,1566833,4034269,4381898,11578861,13437499,19750934,59380076,80691157,4996866334]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr51,fr28,fr55,fr53,fr35,fr19,fr56,fr30,fr57],[4,40268208,345254348,19987465336,53749996,96300185,293835427,16295125,79003736,202469914,273721204,4934872,6267332,52575585]⟩,⟨[fr213,fr1,fr2,fr3,fr6,fr20,fr9,fr33,fr28,fr53,fr35,fr19,fr30,fr58],[1,10067052,137531447,76298920,86313587,4996866334,13437499,78766356,78766356,19750934,157532662,84725426,80333189,147228879]⟩,⟨[fr213,fr1,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr56,fr59,fr46],[3,30201156,111349310,258940761,14990599002,40312497,58158690,89070189,59252802,178140228,195402553,88455154,58773725,53458191]⟩,⟨[fr213,fr1,fr3,fr6,fr20,fr9,fr51,fr28,fr35,fr19,fr70,fr71,fr30,fr72],[18,181206936,779435375,1553644566,89943594012,241874982,204675429,706760784,594818952,1535098219,10040551,92734497,28202994,711033624]⟩,⟨[fr213,fr1,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr70,fr76,fr59],[3,30201156,111349310,258940761,14990599002,40312497,4700499,89070189,59252802,178140228,195402553,88455154,53458191,147228879]⟩,⟨[fr213,fr1,fr3,fr6,fr20,fr9,fr21,fr51,fr28,fr35,fr19,fr77,fr78,fr72],[1,10067052,30771989,86313587,4992170724,13437499,1566833,9697432,27525463,25652368,84725426,2347805,11089694,39501868]⟩,⟨[fr213,fr1,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr70,fr90,fr91],[3,30201156,503959654,258940761,14990599002,40312497,4700499,236299068,59252802,472597986,391707725,137531447,441686637,240999567]⟩,⟨[fr213,fr1,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr77,fr92,fr67,fr93],[14,140938728,69402652968,188124986,21935662,(-100183108),67882024,536606725,1178112596,1186155964,276737854,78247446,1208390218,520187298]⟩,⟨[fr213,fr1,fr3,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr77,fr67,fr94],[1,10067052,78247446,4979688768,13437499,1566833,(-1566833),4848716,13178087,50616280,84725426,8588783,86313587,13145694]⟩,⟨[fr213,fr1,fr17,fr3,fr20,fr9,fr21,fr14,fr28,fr53,fr19,fr102,fr67,fr103],[1,10067052,9697432,162612507,4996866334,13437499,1566833,3133716,(-1566833),19750934,84725426,66895690,86313587,80333189]⟩,⟨[fr213,fr1,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr70,fr77,fr67,fr90,fr93],[19,191273988,94057325028,255312481,29769827,(-29769827),716021598,1706730032,1610451084,667990,441567659,1639958153,186255178,681507704]⟩,⟨[fr213,fr1,fr3,fr20,fr9,fr33,fr28,fr52,fr35,fr19,fr77,fr104,fr67,fr94],[9,90603468,1073213450,44922623608,120937491,12254677,12254677,43638444,297409476,762528834,24586699,26356174,776822283,355516812]⟩,⟨[fr213,fr1,fr3,fr6,fr20,fr9,fr21,fr14,fr28,fr53,fr19,fr70,fr110,fr111],[1,10067052,114431092,86313587,4996866334,13437499,1566833,3133716,(-1566833),19750934,103791512,19066086,66895690,80333189]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr70,fr77,fr94],[10,100670520,863135870,49845284526,134374990,15668330,(-15668330),72685583,131780870,506162800,863386542,16132282,61689407,131456940]⟩,⟨[fr213,fr1,fr3,fr6,fr20,fr9,fr21,fr51,fr28,fr53,fr35,fr19,fr70,fr114],[6,60402312,75469741,517881522,29981198004,80624994,9400998,147228879,472598136,118505604,356280456,538033985,29681429,40312497]⟩,⟨[fr213,fr1,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr70,fr116,fr59],[3,30201156,111349310,258940761,14990599002,40312497,4700499,89070189,59252802,178140228,195402553,88455154,53458191,147228879]⟩,⟨[fr213,fr1,fr17,fr3,fr20,fr9,fr21,fr14,fr28,fr19,fr116,fr72,fr67,fr103],[1,10067052,9697432,162612507,4996866334,13437499,1566833,57921360,(-28960655),84725426,27393822,39501868,86313587,68225143]⟩,⟨[fr213,fr1,fr17,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr136,fr102],[1,10067052,9697432,76298920,86313587,4996866334,13437499,1566833,78766356,19750934,157532662,84725426,80333189,147228879]⟩,⟨[fr213,fr1,fr3,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr146,fr67,fr94],[1,10067052,95425012,4996866334,13437499,1566833,(-1566833),13437499,13178087,50616280,84725426,17177566,86313587,13145694]⟩,⟨[fr213,fr1,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr147,fr146,fr67,fr93],[5,50335260,24984331670,67187495,7834165,(-55546671),162612507,280596712,539356436,423627130,47712506,276737854,431567935,363684084]⟩]
private theorem frk13:FQ.allOk 13 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr213,fr1,fr6,fr20,fr9,fr33,fr28,fr53,fr35,fr19,fr161,fr100,fr102,fr162],[1,10067052,86313587,4996866334,13437499,78766356,78766356,19750934,157532662,46575966,38149460,104750948,251979827,80333189]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr90,fr77,fr164],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,229324883,80333189,216179189]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr77,fr167,fr149],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,80333189,13145694,229324883]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr52,fr35,fr19,fr161,fr72,fr168,fr169,fr146],[5,50335260,431567935,24984331670,67187495,39264488,157057702,331041050,92586080,197509340,7834165,12254677,307800056]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr33,fr28,fr53,fr35,fr19,fr161,fr170,fr168,fr171],[1,10067052,86313587,4996866334,13437499,78766356,78766356,19750934,157532662,46575966,38149460,104750948,80333189,251979827]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr28,fr52,fr35,fr19,fr161,fr72,fr170,fr172],[29,291944508,2503094023,144909123686,389687471,591090758,(-591090758),345952182,201625762,2215583469,241453885,1145554172,1135040491,545652601]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr77,fr173,fr174],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,80333189,229324883,216179189]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr77,fr175,fr149],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,80333189,13145694,229324883]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr161,fr72,fr146],[2,20134104,172627174,9993732668,26874998,3133666,(-3133666),26874998,26356174,101232560,160339427,9111425,26291388,61689407]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr28,fr52,fr35,fr19,fr161,fr147,fr187,fr72],[29,291944508,2503094023,144909123686,389687471,45438157,(-591090758),345952182,201625762,2215583469,241453885,545652601,1135040491,1145554172]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr110,fr77,fr169],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,229324883,80333189,216179189]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr77,fr171,fr149],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,80333189,13145694,229324883]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr161,fr146,fr72],[2,20134104,172627174,9993732668,26874998,3133666,(-3133666),26874998,26356174,101232560,160339427,9111425,61689407,26291388]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr28,fr52,fr35,fr19,fr161,fr191,fr170,fr72],[29,291944508,2503094023,144909123686,389687471,45438157,(-591090758),345952182,201625762,2215583469,241453885,545652601,1135040491,1145554172]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr173,fr77,fr174],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,229324883,80333189,216179189]⟩,⟨[fr213,fr1,fr25,fr6,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr175,fr146],[5,50335260,20171345,431567935,24984331670,67187495,7834165,(-7834165),80333189,98754670,305664176,403455785,13145694,112179218]⟩,⟨[fr213,fr1,fr2,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr173,fr192],[1,10067052,137531447,76298920,86313587,4996866334,13437499,1566833,78766356,19750934,157532662,84725426,147228879,80333189]⟩,⟨[fr213,fr1,fr25,fr6,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr193,fr31],[7,70469364,153564795,604195109,34978064338,94062493,10967831,(-136292743),137531447,138256538,277539952,439513187,125324912,207180870]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr34,fr77,fr47],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,229324883,80333189,216179189]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr53,fr35,fr19,fr77,fr48,fr149],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,80333189,13145694,229324883]⟩,⟨[fr213,fr1,fr25,fr6,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr48,fr146],[5,50335260,20171345,431567935,24984331670,67187495,7834165,(-7834165),80333189,98754670,305664176,403455785,13145694,112179218]⟩,⟨[fr213,fr1,fr2,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr34,fr194],[1,10067052,137531447,76298920,86313587,4996866334,13437499,1566833,78766356,19750934,157532662,84725426,147228879,80333189]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr52,fr53,fr35,fr19,fr77,fr200],[12,120804624,1035763044,59857244838,161249988,36329588,171089990,(-36329588),143729587,237011208,712560912,845615122,52575585,17527592]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr21,fr36,fr28,fr52,fr53,fr35,fr19,fr203,fr204],[4,40268208,345254348,19987465336,53749996,6267332,138814240,(-23793326),88801984,131579321,307621084,200087464,17525994,105151170]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr33,fr28,fr52,fr53,fr35,fr19,fr198,fr77,fr199],[7,70469364,604195109,34873953658,94062493,121382732,121382732,33941012,138256538,586750522,593077982,256634985,52055340,132350563]⟩,⟨[fr213,fr1,fr3,fr6,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr161,fr198,fr206],[3,30201156,209501896,258940761,14990599002,40312497,4700499,236299068,59252802,472597986,244478846,9697432,441686637,240999567]⟩,⟨[fr213,fr1,fr2,fr3,fr6,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr205],[1,10067052,17177566,9111425,86313587,4996866334,13437499,1566833,(-1566833),13437499,13178087,50616280,84725426,13145694]⟩,⟨[fr213,fr1,fr17,fr3,fr6,fr20,fr9,fr21,fr28,fr55,fr53,fr35,fr22,fr23],[1,10067052,9697432,27222627,86313587,4996866334,13437499,1566833,29690063,49076293,19750934,59380076,(-111579746),31256896]⟩,⟨[fr213,fr3,fr4,fr6,fr7,fr9,fr10,fr21,fr51,fr27,fr28,fr55,fr38,fr39],[3,39987323,1294774,192525287,52090130,30021510501,14990599002,4700499,21929624,7162672,53925701,4614961,(-10068400),(-30201156)]⟩,⟨[fr213,fr3,fr4,fr6,fr7,fr9,fr10,fr21,fr51,fr27,fr28,fr55,fr208,fr209],[3,39987323,1294774,192525287,52090130,30021510501,14990599002,4700499,21929624,7162672,53925701,4614961,(-1348),10067052]⟩,⟨[fr213,fr3,fr4,fr6,fr7,fr9,fr10,fr21,fr26,fr51,fr27,fr28,fr55,fr210],[3,39987323,1294774,192525287,52090130,30021510501,14990599002,4700499,20132756,21929624,7162672,53925701,4614961,10068400]⟩,⟨[fr255,fr1,fr17,fr25,fr256,fr6,fr7,fr9,fr10,fr228,fr14,fr19,fr257],[1,2033175,2137994,12741827,11059042,30425460,2105896,10004212142,5002106246,1053123,26858,9375057,3282957]⟩]
private theorem frk14:FQ.allOk 13 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr255,fr1,fr3,fr7,fr9,fr10,fr263,fr228,fr14,fr15,fr19,fr234,fr67],[1,2033175,15762779,4243890,10006350136,5002106246,2137994,1053123,26858,4427920,13564908,217140,28287466]⟩,⟨[fr255,fr1,fr6,fr13,fr9,fr10,fr228,fr14,fr36,fr19,fr264,fr234,fr96],[1,2033175,39488283,6565914,10004212142,5002106246,1053123,26858,4427920,26112548,8671810,8704920,6956927]⟩,⟨[fr255,fr1,fr4,fr25,fr6,fr7,fr9,fr10,fr228,fr14,fr36,fr269,fr238],[3,6099525,5051955,22521379,80217338,17376730,30012636426,15006318738,3159369,80574,4645060,4319350,11059042]⟩,⟨[fr255,fr1,fr17,fr3,fr6,fr20,fr228,fr14,fr22,fr24,fr214,fr248,fr84],[1,2033175,2137994,2529007,32531356,5002106246,1053123,26858,30540468,6565914,8671810,350,8638700]⟩,⟨[fr255,fr1,fr17,fr3,fr6,fr20,fr228,fr14,fr22,fr24,fr248,fr273,fr274],[1,2033175,2137994,2529007,32531356,5002106246,1053123,26858,30540468,6565914,350,8671810,8704920]⟩,⟨[fr255,fr1,fr25,fr6,fr7,fr20,fr228,fr14,fr36,fr215,fr22,fr248,fr238],[1,2033175,10386693,23859546,8671810,5002106246,1053123,26858,4427920,8638700,(-18961385),350,6565914]⟩,⟨[fr255,fr1,fr17,fr3,fr6,fr9,fr10,fr278,fr228,fr14,fr216,fr279,fr269],[1,2033175,4243890,2529007,32531356,10034752610,5002106246,30540468,1053123,26858,17376730,2105896,4335905]⟩,⟨[fr255,fr1,fr17,fr25,fr6,fr9,fr10,fr278,fr228,fr14,fr15,fr279,fr280],[1,2033175,4243890,14847723,32531356,10019904887,5002106246,15692745,1053123,26858,17376730,2105896,4352460]⟩,⟨[fr255,fr1,fr17,fr25,fr6,fr7,fr9,fr10,fr228,fr14,fr15,fr216,fr19],[1,2033175,2137994,8248699,30425460,2105896,10004212142,5002106246,1053123,26858,6565914,4493128,13868185]⟩,⟨[fr255,fr1,fr17,fr3,fr6,fr20,fr228,fr14,fr216,fr22,fr214,fr248,fr269],[1,2033175,2137994,2529007,32531356,5002106246,1053123,26858,11059042,30540468,2105896,350,3282957]⟩,⟨[fr255,fr1,fr17,fr3,fr6,fr9,fr10,fr278,fr228,fr14,fr282,fr283,fr269],[1,2033175,4243890,2529007,32531356,10034752610,5002106246,30540468,1053123,26858,17376730,2105896,4335905]⟩,⟨[fr255,fr1,fr17,fr25,fr6,fr9,fr10,fr278,fr228,fr14,fr15,fr283,fr280],[1,2033175,4243890,14847723,32531356,10019904887,5002106246,15692745,1053123,26858,17376730,2105896,4352460]⟩,⟨[fr255,fr1,fr17,fr25,fr6,fr7,fr9,fr10,fr228,fr14,fr15,fr282,fr19],[1,2033175,2137994,8248699,30425460,2105896,10004212142,5002106246,1053123,26858,6565914,4493128,13868185]⟩,⟨[fr255,fr1,fr3,fr6,fr20,fr228,fr14,fr36,fr284,fr285,fr22,fr214,fr248],[1,2033175,6956927,32531356,5002106246,1053123,26858,4427920,6565914,8638700,26112548,8671810,350]⟩,⟨[fr255,fr1,fr17,fr25,fr6,fr9,fr10,fr278,fr228,fr14,fr15,fr286,fr287],[1,2033175,4243890,6142803,32531356,10028609807,5002106246,24397665,1053123,26858,8671810,8704920,2105896]⟩,⟨[fr255,fr1,fr25,fr6,fr7,fr9,fr10,fr278,fr228,fr14,fr36,fr15,fr288],[1,2033175,10386693,28178896,4352460,10006847507,5002106246,2635365,1053123,26858,108570,4319350,2246564]⟩,⟨[fr255,fr25,fr6,fr7,fr289,fr228,fr26,fr14,fr36,fr51,fr27,fr28,fr19,fr54],[3,32457489,81167192,9687884,350,3159369,6099525,2034527,2398146,5442632,3369496,12958050,4535899,15006318738]⟩,⟨[fr255,fr25,fr6,fr20,fr10,fr228,fr26,fr14,fr36,fr27,fr28,fr19,fr29,fr290],[1,4699265,22350800,5002106071,175,1053123,2033175,12240589,2952284,5090278,(-5090278),2527807,737818,7196174]⟩,⟨[fr255,fr1,fr25,fr6,fr7,fr20,fr10,fr33,fr36,fr28,fr19,fr29,fr35,fr34],[3,6099525,15149518,81270461,16323607,15006318213,525,3159369,9910675,3159369,1266783,3266227,6238164,16324657]⟩,⟨[fr255,fr4,fr25,fr7,fr20,fr10,fr228,fr36,fr27,fr37,fr28,fr29,fr38,fr39],[1,101267741,34246239,12247716,5002106071,175,1053123,8003826,10141820,39650058,(-10141820),18037076,(-22343673),(-2033175)]⟩,⟨[fr255,fr1,fr17,fr6,fr20,fr10,fr228,fr28,fr19,fr56,fr59,fr53,fr35,fr295],[2,4066350,900759,65062712,10004212142,350,2106246,17376730,58551929,14847723,2529007,8704920,34699744,13164938]⟩,⟨[fr255,fr17,fr25,fr6,fr7,fr20,fr10,fr33,fr27,fr28,fr19,fr56,fr38,fr39],[3,5327399,18527739,72564841,1085533,15006318213,525,3159369,11971847,2072786,20864145,10885264,(-2034527),(-6099525)]⟩,⟨[fr255,fr4,fr6,fr20,fr10,fr228,fr36,fr51,fr27,fr55,fr208,fr209,fr298,fr299],[1,18994495,23826436,5002106071,175,1053123,14847723,1450820,4352460,4319350,(-7185588),677725,11182437,21960143]⟩,⟨[fr255,fr4,fr25,fr6,fr7,fr20,fr10,fr228,fr36,fr27,fr28,fr208,fr209,fr300],[5,30538009,52281021,118950174,21588522,25010530355,875,5265615,369072,11059042,(-11059042),(-29029624),3388625,10885264]⟩,⟨[fr255,fr17,fr3,fr6,fr20,fr10,fr33,fr28,fr19,fr208,fr209,fr30,fr301,fr302],[1,2137994,2529007,32531356,5002106071,175,17376730,17376730,30540468,33371152,677725,16323607,32647564,4352460]⟩,⟨[fr255,fr17,fr4,fr25,fr6,fr7,fr20,fr10,fr21,fr28,fr208,fr209,fr46,fr303],[1,2137994,58356869,27946441,17293632,15237724,5002106071,175,6565914,(-6565914),(-14514136),677725,7619037,21770528]⟩,⟨[fr255,fr6,fr20,fr10,fr21,fr36,fr28,fr19,fr56,fr59,fr208,fr209,fr46,fr304],[3,97594068,15006318213,525,4460018,20542349,10777706,57014370,1173039,14064685,17408488,2033175,7619387,26114760]⟩,⟨[fr255,fr17,fr25,fr6,fr7,fr20,fr10,fr228,fr26,fr27,fr28,fr19,fr56,fr210],[3,8486768,18527739,75724210,4244902,15006318213,525,3159369,4064998,8812478,2072786,20864145,10885264,2034527]⟩,⟨[fr255,fr17,fr3,fr207,fr20,fr10,fr228,fr26,fr14,fr28,fr19,fr67,fr309,fr53],[1,2137994,35060363,15270834,5002106071,175,1053123,2033175,32601701,(-15270834),30540468,32531356,32647564,4352460]⟩,⟨[fr255,fr1,fr17,fr3,fr4,fr7,fr20,fr10,fr33,fr14,fr28,fr311,fr67,fr29],[1,2033175,34787308,18736756,18432103,16324307,5002106071,175,1053123,30569926,(-15271534),16324657,16207049,11971847]⟩,⟨[fr255,fr1,fr3,fr20,fr10,fr33,fr28,fr19,fr70,fr67,fr312,fr35,fr59,fr53],[3,6099525,68257187,15006318213,525,3159369,52131240,73159453,30509920,97594068,48972921,104181906,48971871,13057380]⟩,⟨[fr255,fr1,fr3,fr20,fr10,fr33,fr28,fr19,fr70,fr67,fr35,fr58,fr49,fr53],[3,6099525,166200229,15006318213,525,52130190,52130190,122130974,30509570,97594068,104179806,97942692,48970821,13057380]⟩]
private theorem frk15:FQ.allOk 13 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr255,fr1,fr3,fr20,fr10,fr21,fr28,fr52,fr19,fr67,fr35,fr50,fr100,fr53],[1,2033175,13267813,5002106071,175,4415820,(-4415820),4358510,30540468,32531356,8575542,5468943,6579026,4352460]⟩,⟨[fr255,fr1,fr3,fr20,fr10,fr33,fr28,fr52,fr19,fr70,fr67,fr35,fr90,fr53],[5,10165875,119205514,25010530355,875,5265615,5265615,16323607,165463207,12760867,162656780,75691368,16325357,21762300]⟩,⟨[fr255,fr3,fr7,fr20,fr10,fr228,fr51,fr27,fr28,fr19,fr70,fr67,fr38,fr39],[9,143730613,29062602,45018954639,1575,9478107,16327896,10109538,38874150,120574148,2398496,243500526,(-6103581),(-18298575)]⟩,⟨[fr255,fr3,fr7,fr20,fr10,fr228,fr51,fr27,fr28,fr19,fr70,fr67,fr208,fr209],[9,143730613,29062602,45018954639,1575,9478107,16327896,10109538,38874150,120574148,2398496,243500526,(-4056),6099525]⟩,⟨[fr255,fr3,fr7,fr20,fr10,fr228,fr26,fr51,fr27,fr28,fr19,fr70,fr67,fr210],[9,143730613,29062602,45018954639,1575,9478107,12194994,16327896,10109538,38874150,120574148,2398496,243500526,6103581]⟩,⟨[fr255,fr4,fr25,fr7,fr20,fr10,fr33,fr26,fr14,fr36,fr37,fr28,fr329,fr29],[1,162118661,32139993,32531356,5002106071,175,1053123,2033175,65017199,30393712,16207049,(-31478583),32531706,28178896]⟩,⟨[fr255,fr1,fr6,fr20,fr10,fr36,fr51,fr28,fr19,fr46,fr53,fr35,fr58,fr78],[3,6099525,97594068,15006318213,525,44543169,17376730,52130190,47078235,3159369,13057380,34672886,33580421,39898109]⟩,⟨[fr255,fr1,fr2,fr3,fr20,fr10,fr33,fr28,fr52,fr19,fr53,fr35,fr102,fr67],[5,10165875,21957244,93683780,25010530355,875,5265615,5265615,16323607,152702340,21762300,75691368,16325357,162656780]⟩,⟨[fr255,fr1,fr17,fr6,fr20,fr10,fr33,fr28,fr19,fr53,fr35,fr341,fr102,fr96],[1,2033175,2137994,35060363,5002106071,175,1053123,1053123,30540468,4352460,2079388,16323607,16323957,2529007]⟩,⟨[fr255,fr1,fr25,fr6,fr20,fr10,fr33,fr36,fr28,fr52,fr19,fr35,fr338,fr342],[4,8132700,21293059,130125424,20008424284,700,4212492,6686098,4212492,7619037,94182715,38793700,34819680,7620437]⟩,⟨[fr255,fr17,fr25,fr6,fr7,fr20,fr10,fr21,fr51,fr28,fr19,fr46,fr38,fr39],[3,971350,34855635,84536688,13057380,15006318213,525,3369846,5442632,12958050,4536249,6529215,(-2034527),(-6099525)]⟩,⟨[fr255,fr6,fr7,fr20,fr10,fr21,fr36,fr28,fr19,fr329,fr46,fr208,fr209,fr343],[1,28178896,4352460,5002106071,175,14879821,6175913,(-23193728),6954715,8313907,15932944,(-47769764),677725,35826985]⟩,⟨[fr255,fr25,fr6,fr7,fr20,fr10,fr33,fr36,fr28,fr52,fr19,fr208,fr209,fr350],[5,26337939,140894480,21762300,25010530355,875,5265615,20872761,5265615,3266227,18442440,16684598,3388625,25030277]⟩,⟨[fr255,fr17,fr25,fr6,fr7,fr20,fr10,fr21,fr26,fr51,fr28,fr19,fr46,fr210],[3,971350,34855635,84536688,13057380,15006318213,525,3369846,4064998,5442632,12958050,4536249,6529215,2034527]⟩,⟨[fr255,fr17,fr25,fr6,fr7,fr20,fr228,fr26,fr14,fr28,fr22,fr23,fr248,fr29],[5,10689970,52650093,130009216,32647564,25010531230,5265615,10165875,32418249,(-11059042),(-30538009),(-11059042),1750,10885264]⟩,⟨[fr255,fr1,fr17,fr25,fr6,fr20,fr228,fr28,fr55,fr22,fr23,fr248,fr53,fr35],[3,6099525,6413982,25060543,97594068,15006318738,3159369,19482626,32647564,(-64029395),19482626,1050,13057380,38884678]⟩,⟨[fr255,fr17,fr25,fr6,fr7,fr20,fr228,fr28,fr55,fr22,fr23,fr248,fr38,fr39],[3,6413982,29413003,84536688,13057380,15006318738,3159369,2072786,10885264,(-33562175),2072786,1050,(-2034527),(-6099525)]⟩,⟨[fr255,fr3,fr6,fr7,fr20,fr228,fr36,fr28,fr22,fr23,fr248,fr208,fr209,fr350],[1,2571357,28178896,4352460,5002106246,1053123,8747270,4319350,4383358,4319350,350,7256392,677725,10885264]⟩,⟨[fr255,fr17,fr25,fr6,fr7,fr20,fr228,fr26,fr28,fr55,fr22,fr23,fr248,fr210],[3,6413982,29413003,84536688,13057380,15006318738,3159369,4064998,2072786,10885264,(-33562175),2072786,1050,2034527]⟩]
private theorem frk16:FQ.allOk 13 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr12,fr1,fr17,fr20,fr9,fr21,fr28,fr52,fr35,fr19,fr99,fr72,fr67,fr100,fr101],[40,447546600,9384486398,199854365760,609628760,72817120,(-1595385970),1278472174,1923114756,6332243020,152256885,7858584440,3348721680,5421431986,304513770]⟩,⟨[fr12,fr1,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr99,fr72,fr119,fr67,fr120],[204,2282487660,1019257265376,3109106676,371367312,635288742,6718360808,9835078411,28144010516,22386803372,281128312,593351762,562256624,17078480568,3817939174]⟩,⟨[fr12,fr1,fr17,fr6,fr20,fr9,fr21,fr28,fr52,fr35,fr19,fr99,fr72,fr136,fr137],[118,1320262470,12550540204,9878728956,589570378992,1798404842,214810504,3505105990,1826060474,14314447976,17164449314,373374431,20151488908,7453660804,746748862]⟩,⟨[fr12,fr1,fr17,fr20,fr9,fr28,fr52,fr35,fr19,fr99,fr72,fr142,fr67,fr104,fr143],[2,22377330,202794812,9992718288,30481438,(-77266210),63878098,100979872,318887686,7726621,397480292,15453242,167436084,3640856,268386468]⟩,⟨[fr12,fr1,fr6,fr20,fr9,fr33,fr28,fr53,fr35,fr19,fr196,fr197,fr198,fr77,fr199],[70,783206550,5860262940,348183865982,1066850330,3291092510,3385094495,1923278350,9892733686,5752434310,18800397,18800397,6362827689,780637049,3418522470]⟩,⟨[fr12,fr1,fr4,fr6,fr20,fr9,fr21,fr36,fr28,fr52,fr53,fr35,fr196,fr197,fr205],[11,123075315,947482911,920898462,54959950584,167647909,20024708,1851436874,116168207,440033739,644905006,1992470820,27238583,27238583,286018294]⟩,⟨[fr213,fr1,fr17,fr20,fr9,fr21,fr28,fr52,fr53,fr35,fr19,fr99,fr119,fr67,fr120],[259,2607366468,503289790,1294188380506,3480312241,405809747,832260099,8277854229,12389173586,34775924164,29217567014,363684084,727368168,22355219033,4874910686]⟩,⟨[fr213,fr1,fr17,fr20,fr9,fr21,fr28,fr52,fr35,fr19,fr99,fr72,fr67,fr101,fr222],[59,593956068,19631185022,294815113706,792812441,92443147,5068722207,1694350213,16914842316,16222668614,561193424,24778347172,5092501633,1122386848,10773099594]⟩,⟨[fr213,fr1,fr17,fr20,fr9,fr21,fr28,fr52,fr35,fr19,fr99,fr72,fr67,fr222,fr137],[59,593956068,19631185022,294815113706,792812441,92443147,5068722207,1694350213,16914842316,16222668614,561193424,24778347172,5092501633,10773099594,1122386848]⟩,⟨[fr213,fr1,fr20,fr9,fr21,fr28,fr53,fr35,fr19,fr99,fr77,fr67,fr90,fr224,fr93],[281,2828841612,1391064169432,3775937219,440280073,(-443620023),10577277502,25223286748,23814524606,333995,6527635211,24254117947,2738338192,667990,10041170296]⟩,⟨[fr213,fr1,fr17,fr20,fr9,fr28,fr52,fr35,fr19,fr99,fr72,fr142,fr67,fr104,fr143],[160,1610728320,16307384548,799498613440,2149999840,(-6167400950),4956904186,7492806844,25890870060,616740095,30989902680,1233480190,13810173920,250693280,21361312894]⟩,⟨[fr213,fr1,fr6,fr20,fr9,fr33,fr28,fr53,fr35,fr19,fr196,fr197,fr198,fr77,fr199],[35,352346820,3020975545,174178244008,470312465,1443317170,1485743435,860987750,4395640484,2965389910,8485253,8485253,2797186496,356038841,1498156325]⟩,⟨[fr213,fr1,fr4,fr6,fr20,fr9,fr21,fr36,fr28,fr52,fr53,fr35,fr196,fr197,fr205],[22,221475144,1668626000,1898898914,109931059348,295624978,34470326,3532585372,228419584,821404798,1210032599,3742457260,52577982,52577982,552095178]⟩,⟨[fr255,fr1,fr4,fr20,fr10,fr33,fr36,fr28,fr52,fr196,fr53,fr35,fr102,fr335,fr67],[35,71161125,2669656072,175073712485,6125,36859305,3738572452,325961865,750290881,57820512,1308746340,3652147224,172098011,57820512,1138597460]⟩]
private theorem frk17:FQ.allOk 14 frc17=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem peakE64denx66:EvenRules53 64 ⟨167421866,83703824,-82177633,44207726,32196067,-10743134,-43795930,-1820428,11188665,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.so h.oddLimit un ut erz
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (0) with d0x0|d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.hc h.q.hv.1 h.q.hr h.bi h.so h.oddLimit re un ut hg hw d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.oddLimit un ut hg hw d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya hg hw d1x0 d1x1 d1x2
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 3 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.so un ut cm hg la high.eq d0x0 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 4 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut ay high.eq d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 5 ζ h.q.hv.1 h.q.hv.2 h.so un ut ie la hw high.eq d0x0 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
   ·rcases step53 r (52) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 6 ζ h.q.he.2 h.q.hv.1 h.bi h.so un ut ya cm hg high.eq d0x0 d1x0 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 7 ζ h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut cm hg d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 8 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut ya cm hg high.eq d0x0 d3x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 9 ζ h.q.hc h.q.he.1 h.bi un ya ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 10 ζ h.q.hc h.bi h.pay.pole.1 un lm high.eq high.w2 d0x0 d1x0 d2x0 d3x1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 12 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un lm high.eq d1x0 d2x0 d3x1 d5x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ya d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d5x1 d5x2
       ·rcases step53 r (44) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya lm high.eq d1x0 d2x0 d4x0 d6x0 d7x0
        ·rcases step53 p (146) with d7x0|d7x0
         ·rcases step53 w (87) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 0 h.q.he.2 hg high.eq d0x0 d2x0 d3x1 d5x3 d6x0 d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 0 h.q.he.2 high.w5 d1x0 d2x0 d3x1 d8x0 d9x0
           ·rcases step53 a (7) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 16 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 17 ζ h.q.hc h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d10x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 18 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d11x0 d12x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d2x0 d3x1 d11x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d6x0 d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·rcases step53 p (156) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 0 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d5x3 d8x0 d10x0 d11x0 d12x0
              ·rcases step53 w (87) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 19 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ya hg high.eq d0x0 d2x0 d6x0 d10x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 h.q.he.2 high.w5 d1x0 d2x0 d3x1 d11x0 d13x0
             ·rcases step53 a (7) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 20 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d10x0 d11x0 d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 21 ζ h.q.hc h.pay.pole.1 un high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d9x0 d10x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 22 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d4x0 d9x0 d10x0 d13x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (23) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.q.he.2 ya hg high.eq high.w5 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 w (90) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 23 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya hg high.eq d0x0 d2x0 d3x1 d10x0 d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 1 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 24 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x0 d12x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 25 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya lm high.eq d0x0 d1x0 d2x0 d3x1 d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 26 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d5x2
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 4 h.q.he.2 high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d8x0|d8x0
          ·rcases step53 p (122) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 a (8) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 1 ζ h.q.hc h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d5x3 d6x0 d9x0 d10x0 d11x0
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 2 h.q.he.2 hg high.eq high.w5 d2x0 d3x1 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 0 h.q.hi ay high.eq d0x0 d1x0 d2x0 d3x1 d5x3 d8x0 d9x0 d12x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·rcases step53 p (156) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 0 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d5x3 d6x0 d10x0 d11x0 d12x0
              ·rcases step53 w (87) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 27 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ya hg high.eq d2x0 d4x0 d6x0 d10x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 h.q.he.2 high.w5 d1x0 d2x0 d3x1 d11x0 d13x0
             ·rcases step53 p (126) with d12x0|d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 28 ζ h.q.hc h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d10x0 d11x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 1 h.q.he.2 ay high.eq high.w5 d1x0 d2x0 d3x1 d5x3 d8x0 d12x0 d13x0
              ·rcases step53 a (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 20 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d10x0 d11x0 d13x0
               ·rcases step53 k (54) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 21 ζ h.q.hc h.pay.pole.1 un high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0 d10x0 d13x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 29 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay high.eq d1x0 d2x0 d7x0 d8x0 d10x0 d14x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
          ·rcases splitGap53 h.q.hp (by decide) (23) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.q.he.2 ya hg high.eq high.w5 d2x0 d3x1 d8x0 d9x0
           ·rcases step53 w (90) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 23 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya hg high.eq d0x0 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 k (54) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 1 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 24 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d7x0 d11x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d2x0 d3x1 d8x0
          ·rcases step53 p (158) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 2 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d5x3 d6x0 d7x0 d9x0
           ·rcases step53 r (44) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 2 h.q.he.2 hg lm d2x0 d3x1 d4x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 30 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d7x0 d10x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d2x0 d3x1 d8x0
          ·rcases step53 p (119) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·rcases step53 r (47) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 3 ζ h.q.hc h.q.he.2 h.pay.pole.1 un high.eq high.w5 d1x0 d2x0 d5x3 d6x0 d9x0 d10x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 2 h.q.he.2 ay high.eq d0x0 d1x0 d2x0 d3x1 d5x3 d9x0 d11x0 d12x0
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.q.he.2 ya hg high.eq high.w5 d2x0 d3x1 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 31 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d10x0 d12x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 k (54) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 0 ζ h.q.hc h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 1 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 5 h.q.hv.1 hg ie high.eq d3x0 d3x1 d5x0 d6x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 3 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 d5x0 d8x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d5x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 5 h.q.hv.1 ie lm high.eq d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 3 h.q.hv.1 h.q.hv.2 hg ie lm d5x0 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 2 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg high.eq high.w5 d4x0 d6x0
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 r (46) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 3 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d9x0|d9x0
           ·rcases step53 r (48) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 4 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d6x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 5 ζ h.q.hc h.bi h.pay.pole.1 un high.w5 d1x0 d2x0 d3x2 d7x0 d9x0 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 6 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d8x0 d9x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 7 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases step53 r (50) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 8 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d8x0 d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 9 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 10 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d7x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.1 high.eq d1x0 d3x1 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (23) with d6x0|d6x0
        ·rcases step53 p (374) with d7x0|d7x0
         ·rcases step53 w (89) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 1 h.q.hv.1 hg ie high.eq d0x0 d3x3 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.w5 d1x0 d6x0 d8x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 11 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d5x0 d6x0 d8x0
        ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 r (48) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 12 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d6x0 d7x0 d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 13 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d7x0 d8x0 d9x0
           ·rcases step53 k (53) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 7 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 14 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d9x0 d10x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.he.1 high.eq d1x0 d3x1 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 8 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d6x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 15 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with d9x0|d9x0|d9x0
           ·rcases step53 r (50) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 16 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 9 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 17 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 18 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 19 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d10x0
            ·rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·rcases step53 r (52) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 20 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 21 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 22 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 23 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d10x0 d11x0
             ·rcases step53 p (390) with d12x0|d12x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 4 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x3 d12x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 24 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 2 h.q.he.1 h.q.hv.1 ie high.eq d0x0 d1x0 d3x3 d12x0 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 25 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 5 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d3x3 d12x0 d15x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 26 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 24 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 27 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x2 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 25 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d15x0
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 5 h.q.hv.1 hg ie high.eq d3x0 d3x1 d5x0 d6x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 3 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 d5x0 d8x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d5x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 5 h.q.hv.1 ie lm high.eq d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 3 h.q.hv.1 h.q.hv.2 hg ie lm d5x0 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 2 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg high.eq high.w5 d4x0 d6x0
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 r (46) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 3 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d9x0|d9x0
           ·rcases step53 r (48) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 4 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d6x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 5 ζ h.q.hc h.bi h.pay.pole.1 un high.w5 d1x0 d2x0 d3x2 d7x0 d9x0 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 6 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d8x0 d9x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 7 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases step53 r (50) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 8 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d8x0 d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 9 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 10 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d7x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.1 high.eq d1x0 d3x1 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (23) with d6x0|d6x0
        ·rcases step53 p (374) with d7x0|d7x0
         ·rcases step53 w (89) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 1 h.q.hv.1 hg ie high.eq d0x0 d3x3 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.w5 d1x0 d6x0 d8x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 11 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d5x0 d6x0 d8x0
        ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 r (48) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 12 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d6x0 d7x0 d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 13 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d7x0 d8x0 d9x0
           ·rcases step53 k (53) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 7 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 14 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d9x0 d10x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.he.1 high.eq d1x0 d3x1 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 8 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d6x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 15 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with d9x0|d9x0|d9x0
           ·rcases step53 r (50) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 16 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 9 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 17 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 18 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 19 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d10x0
            ·rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·rcases step53 r (52) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 20 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 21 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 22 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 23 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d10x0 d11x0
             ·rcases step53 p (390) with d12x0|d12x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 4 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x3 d12x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 24 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 2 h.q.he.1 h.q.hv.1 ie high.eq d0x0 d1x0 d3x3 d12x0 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 25 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 5 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d3x3 d12x0 d15x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 26 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 24 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 27 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x2 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 25 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d15x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w2 d0x0 d1x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 30 ζ h.q.hv.1 h.q.ha h.b0 h.bi h.so un ut ya lm la high.eq d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 31 ζ h.q.hv.1 h.q.ha h.b0 h.bi h.so un ut ya lm la high.eq d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 0 ζ h.q.hi h.q.hv.1 h.bi h.so un ut ya cm lm la high.eq high.w2 d1x1
theorem peakE64gapx66:EvenRules53 64 ⟨162612507,76298920,-84725426,39501868,28960655,-9697482,-39264488,-1566833,10067052,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.oddLimit un ut ezr erz hz.hw
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases step53 k (0) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 1 ζ h.q.hc h.q.hv.1 h.q.hr h.bi h.so h.oddLimit re un ut hg hw d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.oddLimit un ut hg hw d0x0 d1x0
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases step53 k (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d0x2 d0x3 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un hg hw d0x0 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 ya d0x1 d1x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 5 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi un ut cm hg la high.eq d0x0 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 6 ζ h.q.hc h.q.he.1 h.b0 h.bi h.so un ut ay ie high.eq d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 7 ζ h.q.hv.1 h.q.hv.2 h.so un ut ie la hw high.eq d0x0 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
   ·rcases step53 r (52) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 8 ζ h.q.he.2 h.q.hv.1 h.bi h.so un ut ya cm hg high.eq d0x0 d1x0 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 9 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut cm hg d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 10 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut ya cm hg high.eq d0x0 d3x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 11 ζ h.q.hc h.q.he.1 h.bi un ya ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 12 ζ h.q.hc h.bi h.pay.pole.1 un lm high.eq high.w2 d0x0 d1x0 d2x0 d3x1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un lm high.eq d1x0 d2x0 d3x1 d5x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ya d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 16 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d5x1 d5x2
       ·rcases step53 r (44) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya lm high.eq d1x0 d2x0 d4x0 d6x0 d7x0
        ·rcases step53 p (146) with d7x0|d7x0
         ·rcases step53 w (87) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 0 h.q.he.2 hg high.eq d0x0 d2x0 d3x1 d5x3 d6x0 d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 0 h.q.he.2 high.w5 d1x0 d2x0 d3x1 d8x0 d9x0
           ·rcases step53 a (7) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 19 ζ h.q.hc h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d10x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 20 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d11x0 d12x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d2x0 d3x1 d11x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d6x0 d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·rcases step53 p (156) with d12x0|d12x0
              ·rcases step53 a (4) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 3 h.q.he.2 high.eq d1x0 d2x0 d3x1 d5x3 d6x0 d8x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 10 h.q.he.2 hg high.eq high.w5 d2x0 d3x1 d11x0 d13x0
              ·rcases step53 w (87) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 21 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ya hg high.eq d0x0 d2x0 d6x0 d10x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 h.q.he.2 high.w5 d1x0 d2x0 d3x1 d11x0 d13x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 22 ζ h.q.hc h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d10x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 23 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d4x0 d9x0 d10x0 d12x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (23) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.q.he.2 ya hg high.eq high.w5 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 w (90) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 24 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya hg high.eq d0x0 d2x0 d3x1 d10x0 d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 1 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 25 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x0 d12x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 26 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya lm high.eq d0x0 d1x0 d2x0 d3x1 d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 27 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d5x2
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 4 h.q.he.2 high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d8x0|d8x0
          ·rcases step53 p (122) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 a (8) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 6 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d5x3 d9x0 d10x0 d11x0
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 2 h.q.he.2 hg high.eq high.w5 d2x0 d3x1 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 0 h.q.hi ay high.eq d0x0 d1x0 d2x0 d3x1 d5x3 d8x0 d9x0 d12x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·rcases step53 p (156) with d12x0|d12x0
              ·rcases step53 a (4) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 7 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d5x3 d6x0 d10x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 10 h.q.he.2 hg high.eq high.w5 d2x0 d3x1 d11x0 d13x0
              ·rcases step53 a (4) with d13x0|d13x0
               ·rcases step53 p (158) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 8 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d5x3 d6x0 d10x0 d13x0 d14x0
                ·rcases step53 w (87) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 28 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ya hg high.eq d2x0 d4x0 d6x0 d10x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 11 h.q.he.2 high.eq high.w5 d1x0 d2x0 d3x1 d13x0 d15x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 10 h.q.he.2 hg high.eq high.w5 d2x0 d3x1 d11x0 d13x0
             ·rcases step53 p (126) with d12x0|d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 9 ζ h.q.hc h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d5x3 d7x0 d10x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 1 h.q.he.2 ay high.eq high.w5 d1x0 d2x0 d3x1 d5x3 d8x0 d12x0 d13x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 22 ζ h.q.hc h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d7x0 d10x0 d11x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 23 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d7x0 d8x0 d10x0 d13x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
          ·rcases splitGap53 h.q.hp (by decide) (23) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.q.he.2 ya hg high.eq high.w5 d2x0 d3x1 d8x0 d9x0
           ·rcases step53 w (90) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 24 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya hg high.eq d0x0 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 k (54) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 1 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 25 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d7x0 d11x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d2x0 d3x1 d8x0
          ·rcases step53 p (158) with d9x0|d9x0
           ·rcases step53 r (44) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 2 h.q.he.2 hg lm d2x0 d3x1 d4x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 4 h.q.he.2 high.eq d1x0 d2x0 d3x1 d5x3 d6x0 d7x0 d9x0 d10x0
           ·rcases step53 r (44) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 2 h.q.he.2 hg lm d2x0 d3x1 d4x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d7x0 d10x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d2x0 d3x1 d8x0
          ·rcases step53 p (119) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·rcases step53 r (47) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 10 ζ h.q.hc h.q.he.2 h.pay.pole.1 un high.eq high.w5 d1x0 d2x0 d5x3 d6x0 d9x0 d10x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 2 h.q.he.2 ay high.eq d0x0 d1x0 d2x0 d3x1 d5x3 d9x0 d11x0 d12x0
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.q.he.2 ya hg high.eq high.w5 d2x0 d3x1 d11x0 d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 12 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 30 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d10x0 d13x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 k (54) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 31 ζ h.q.hc h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 30 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 5 h.q.hv.1 hg ie high.eq d3x0 d3x1 d5x0 d6x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 3 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 d5x0 d8x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d5x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 5 h.q.hv.1 ie lm high.eq d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 3 h.q.hv.1 h.q.hv.2 hg ie lm d5x0 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 0 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg high.eq high.w5 d4x0 d6x0
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 r (46) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 1 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d9x0|d9x0
           ·rcases step53 r (48) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 2 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d6x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 3 ζ h.q.hc h.bi h.pay.pole.1 un high.w5 d1x0 d2x0 d3x2 d7x0 d9x0 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 4 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d8x0 d9x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 5 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases step53 r (50) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 6 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d8x0 d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 7 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 8 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d7x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.1 high.eq d1x0 d3x1 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (23) with d6x0|d6x0
        ·rcases step53 p (374) with d7x0|d7x0
         ·rcases step53 w (89) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 1 h.q.hv.1 hg ie high.eq d0x0 d3x3 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.w5 d1x0 d6x0 d8x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 9 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d5x0 d6x0 d8x0
        ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 r (48) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 10 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d6x0 d7x0 d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 11 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d7x0 d8x0 d9x0
           ·rcases step53 k (53) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 7 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 12 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d9x0 d10x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.he.1 high.eq d1x0 d3x1 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 8 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d6x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 13 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with d9x0|d9x0|d9x0
           ·rcases step53 r (50) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 14 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 7 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 15 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 17 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d10x0
            ·rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·rcases step53 r (52) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 18 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 19 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 20 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d10x0 d11x0
             ·rcases step53 p (390) with d12x0|d12x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 11 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x3 d12x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 22 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 2 h.q.he.1 h.q.hv.1 ie high.eq d0x0 d1x0 d3x3 d12x0 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 23 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 12 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d3x3 d12x0 d15x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 24 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 22 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 25 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x2 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 23 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d15x0
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 5 h.q.hv.1 hg ie high.eq d3x0 d3x1 d5x0 d6x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 3 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 d5x0 d8x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d5x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 5 h.q.hv.1 ie lm high.eq d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 3 h.q.hv.1 h.q.hv.2 hg ie lm d5x0 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 0 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg high.eq high.w5 d4x0 d6x0
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 r (46) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 1 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d9x0|d9x0
           ·rcases step53 r (48) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 2 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d6x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 3 ζ h.q.hc h.bi h.pay.pole.1 un high.w5 d1x0 d2x0 d3x2 d7x0 d9x0 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 4 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d8x0 d9x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 5 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases step53 r (50) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 6 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d8x0 d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 7 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 8 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d7x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.1 high.eq d1x0 d3x1 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (23) with d6x0|d6x0
        ·rcases step53 p (374) with d7x0|d7x0
         ·rcases step53 w (89) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 1 h.q.hv.1 hg ie high.eq d0x0 d3x3 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.w5 d1x0 d6x0 d8x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 9 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d5x0 d6x0 d8x0
        ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 r (48) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 10 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d6x0 d7x0 d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 11 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d7x0 d8x0 d9x0
           ·rcases step53 k (53) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 7 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 12 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d9x0 d10x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.he.1 high.eq d1x0 d3x1 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 8 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d6x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 13 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with d9x0|d9x0|d9x0
           ·rcases step53 r (50) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 14 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 7 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 15 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 17 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d10x0
            ·rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·rcases step53 r (52) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 18 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 19 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 20 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d10x0 d11x0
             ·rcases step53 p (390) with d12x0|d12x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 11 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x3 d12x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 22 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 2 h.q.he.1 h.q.hv.1 ie high.eq d0x0 d1x0 d3x3 d12x0 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 23 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 12 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d3x3 d12x0 d15x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 24 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 22 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 25 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x2 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 23 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d15x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 27 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w2 d0x0 d1x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 28 ζ h.q.hi h.q.hv.1 h.bi h.so un ut ya lm la high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 29 ζ h.q.hi h.q.hv.1 h.bi h.so un ut ya lm la high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 30 ζ h.q.hi h.q.hv.1 h.bi h.so un ut ya cm lm la high.eq high.w2 d1x1
theorem planE64rangex66:EvenRules53 64 ⟨35060363,2529007,-30540468,8704920,6565914,-15270234,-8671810,1053123,2033175,13132240,0,5000000000,26858,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 2 ζ h.q.hc h.q.hv.1 h.bi h.so re yn ez ezr erz d0x0 d1x0
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 3 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ezr d0x0 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 5 ζ h.q.hc h.bi h.pay.pole.1 un ay ezr erz d0x0 d1x1 d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay d0x0 d1x1 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 7 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ez erz d0x0 d1x1 d3x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 8 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 2 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 9 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 10 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 8 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 2 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 9 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 10 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 8 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 2 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 9 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 10 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 8 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 2 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 9 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 10 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 8 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 2 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 9 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 10 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 12 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so un ut yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (1) with d3x0|d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk14 31 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so un ut yn hg d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 5 h.q.hv.1 h.q.hs re ie d3x0 d4x0 d5x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 0 ζ h.q.hc h.q.hi h.so un ut ue yn hg hw d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 1 ζ h.q.hc h.bi re un ut yn hg ie d1x0 d3x0 d4x0 d5x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 13 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hg ie d2x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 3 h.q.hv.1 h.q.hv.2 hw d0x0 d2x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x3 d1x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 h.q.he.2 d1x3 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 5 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 yn hg ie d0x0 d1x0 d1x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 4 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 5 h.q.hv.2 hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 11 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 12 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn hg ie d3x0 d4x0 d5x0 d5x3 d5x5
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 15 ζ h.q.hc h.q.hv.2 h.bi h.so un ut uv yn hg ie hw d5x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases h.mains60 high.toHigh53 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 16 ζ h.q.hv.2 h.bi h.so av yn cm hg ie lm la high.eq d0x0 d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases step53 w (77) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 17 ζ h.q.hv.2 h.bi h.pay.pole.1 ut yn cm hg ie la high.eq d0x0 d2x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 14 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 18 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq d0x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 19 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut yn ie la hw high.eq d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d2x0 d4x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 20 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn high.eq d0x0 d1x1 d1x2 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 21 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay la high.eq d0x0 d1x1 d3x0 d3x1
     ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d3x0 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·rcases step53 r (128) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 22 ζ h.q.hv.1 h.bi h.pay.pole.1 ut yn ie lm la high.w2 d3x0 d3x1 d4x0 d6x0
        ·rcases splitMultiple53 hb0 (by decide) (7) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 23 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ie la high.eq d3x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 24 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d3x0 d3x1 d5x0 d6x0 d7x0
       ·rcases step53 k (127) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 25 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya high.eq d3x0 d3x1 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 26 ζ h.bi h.pay.pole.1 ut ya ie high.eq d0x0 d1x1 d1x2 d3x0 d3x1 d5x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 27 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn cm la high.eq d0x0 d1x1 d3x1
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases step53 w (85) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 5 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so hg high.eq d1x2 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 28 ζ h.q.he.2 h.q.hi h.q.ha h.pay.pole.1 ut yn cm hg high.eq d0x0 d2x0 d3x0 d4x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 15 h.q.he.2 lm high.eq d0x0 d1x1 d3x0 d4x0 d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 29 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pole.1 ut ay hg high.eq d1x2 d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 30 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq d0x0 d1x1 d2x0 d3x0 d4x0 d5x2 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d5x1 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 8 h.q.he.2 hg lm d0x0 d1x1 d5x1 d7x0
         ·rcases step53 k (43) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 6 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq d1x1 d1x2 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 16 h.q.hv.1 h.q.hv.2 high.w5 d1x1 d4x0 d7x0 d8x0 d9x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 7 h.q.he.2 h.q.hi h.b0 h.so ay d1x2 d3x0 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 31 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq d0x0 d1x1 d2x0 d4x0 d7x0 d9x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 2 h.q.he.2 d3x0 d8x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 0 ζ h.q.hc h.q.hi h.pay.pole.1 ut ya high.eq high.w5 d0x0 d2x0 d4x0 d9x0 d10x0 d11x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk15 29 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pole.1 ut ay hg high.eq d1x2 d2x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 1 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x1 d2x0 d4x0 d10x0 d11x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 2 ζ h.q.hi h.so h.pay.pole.1 ut yn lm la high.eq d0x0 d1x1 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 3 ζ h.q.hi h.so h.pay.pole.1 ut yn lm la high.eq d0x0 d1x1 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 4 ζ h.q.hi h.so h.pay.pole.1 ut yn cm lm la high.eq d0x0 d1x1 d2x0 d4x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 7 h.q.hv.1 ay ie lm high.eq d1x1 d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 5 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay cm hg ie hw high.eq d1x1 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 17 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg lm d2x0 d5x0
       ·rcases step53 k (52) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 18 h.q.hv.1 h.q.hv.2 ie high.w5 d3x0 d4x0 d5x0 d6x0
        ·rcases step53 w (88) with d7x0|d7x0
         ·rcases step53 p (375) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 8 h.q.hv.1 ie lm high.eq high.w5 d1x3 d3x0 d4x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 9 h.q.hv.1 ie high.eq d1x3 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0
          ·rcases step53 r (44) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 6 ζ h.q.hc h.bi h.pay.pole.1 ut ie lm high.eq d0x0 d2x0 d3x0 d4x0 d5x0 d9x0
           ·rcases step53 p (377) with d10x0|d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 13 ζ h.q.hc h.q.hv.1 h.pay.pole.1 ut ay ie high.eq high.w5 d1x3 d3x0 d4x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 3 h.q.hv.1 h.bi ie high.eq d1x3 d4x0 d6x0 d7x0 d9x0 d10x0 d11x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 7 ζ h.q.hc h.q.he.1 h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d3x0 d4x0 d9x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 8 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq d0x0 d3x0 d4x0 d7x0 d9x0 d11x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d4x0 d6x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 10 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya lm high.eq d0x0 d2x0 d4x0 d4x1
      ·rcases step53 w (257) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 11 ζ h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x0 d1x1 d2x0 d4x0 d4x1 d5x0
       ·rcases step53 r (129) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 19 h.q.hv.1 h.q.hv.2 ie lm high.eq d4x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (64) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 h.q.he.2 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 12 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d4x0 d4x1 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 13 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya cm lm high.eq d0x0 d2x0 d4x1
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 7 h.q.hv.1 ay ie lm high.eq d1x1 d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 5 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay cm hg ie hw high.eq d1x1 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 17 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg lm d2x0 d5x0
       ·rcases step53 k (52) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 18 h.q.hv.1 h.q.hv.2 ie high.w5 d3x0 d4x0 d5x0 d6x0
        ·rcases step53 w (88) with d7x0|d7x0
         ·rcases step53 p (375) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 8 h.q.hv.1 ie lm high.eq high.w5 d1x3 d3x0 d4x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 9 h.q.hv.1 ie high.eq d1x3 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0
          ·rcases step53 r (44) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 6 ζ h.q.hc h.bi h.pay.pole.1 ut ie lm high.eq d0x0 d2x0 d3x0 d4x0 d5x0 d9x0
           ·rcases step53 p (377) with d10x0|d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk17 13 ζ h.q.hc h.q.hv.1 h.pay.pole.1 ut ay ie high.eq high.w5 d1x3 d3x0 d4x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 3 h.q.hv.1 h.bi ie high.eq d1x3 d4x0 d6x0 d7x0 d9x0 d10x0 d11x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 7 ζ h.q.hc h.q.he.1 h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d3x0 d4x0 d9x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 8 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq d0x0 d3x0 d4x0 d7x0 d9x0 d11x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d4x0 d6x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 10 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya lm high.eq d0x0 d2x0 d4x0 d4x1
      ·rcases step53 w (257) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 11 ζ h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x0 d1x1 d2x0 d4x0 d4x1 d5x0
       ·rcases step53 r (129) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 19 h.q.hv.1 h.q.hv.2 ie lm high.eq d4x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (64) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 h.q.he.2 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 12 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d4x0 d4x1 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 13 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya cm lm high.eq d0x0 d2x0 d4x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 14 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn cm hg high.eq d0x0 d0x1 d0x5 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 16 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 20 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 17 ζ h.q.hi h.bi h.so h.pay.pole.1 yn ie high.eq d0x0 d0x1 d0x5 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk16 18 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn cm high.eq high.w2 d0x0 d0x1 d0x5 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
