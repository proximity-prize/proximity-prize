import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 242476704 (.sub (.v 0) (.v 1))) (.mul 121227999 (.v 1))) (.mul (-119017821) (.v 2))) (.mul 63818651 (.v 3))) (.mul 42353644 (.sub (.v 4) (.v 5)))) (.mul (-74781788) (.v 6))) (.mul (-61741178) (.sub (.v 7) (.v 5)))) (.mul 1846465 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17310661 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr8:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr15:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr17:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr18:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr19:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr20:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr21:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr22:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr23:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr24:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr25:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr26:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr27:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr29:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr30:FQ.R:=.le (.k 32) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr31:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr32:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fr33:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 242476704 (.sub (.v 0) (.v 1))) (.mul 121227999 (.v 1))) (.mul (-119017821) (.v 2))) (.mul 63818651 (.v 3))) (.mul 42353644 (.sub (.v 4) (.v 5)))) (.mul (-74781788) (.v 6))) (.mul (-61741178) (.sub (.v 7) (.v 5)))) (.mul 1846465 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17310661 (.v 11))) (.mul 91115891 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr35:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr36:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def fr37:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr38:FQ.R:=.le (.sub (.v 12) (.k 32)) (.v 11)
private noncomputable def fr39:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr40:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr41:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr42:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def fr43:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 1))
private noncomputable def fr44:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr45:FQ.R:=.le (.v 7) (.k 38)
private noncomputable def fr46:FQ.R:=.le (.mul 32 (.add (.k 1) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr47:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 2))
private noncomputable def fr48:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 7)
private noncomputable def fr49:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr50:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr51:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr52:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 32 (.k 2))
private noncomputable def fr53:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 6)
private noncomputable def fr54:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr55:FQ.R:=.eq (.v 8) (.k 32)
private noncomputable def fr56:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr57:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr58:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 12))
private noncomputable def fr59:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr60:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 2)
private noncomputable def fr61:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr62:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def fr63:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr64:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr65:FQ.R:=.eq (.v 12) (.mul 2 (.k 32))
private noncomputable def fr66:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fr67:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr68:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr69:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr70:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 32 (.k 2))
private noncomputable def fr71:FQ.R:=.eq (.v 7) (.mul 3 (.k 32))
private noncomputable def fr72:FQ.R:=.le (.mul 4 (.k 32)) (.v 7)
private noncomputable def fr73:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr74:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr75:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr76:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fr77:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr78:FQ.R:=.le (.v 3) (.k 19)
private noncomputable def fr79:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 13))
private noncomputable def fr80:FQ.R:=.le (.add (.k 19) (.k 1)) (.v 3)
private noncomputable def fr81:FQ.R:=.le (.mul 2 (.add (.k 13) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr82:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr83:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr84:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr85:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr86:FQ.R:=.eq (.v 12) (.k 32)
private noncomputable def fr87:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr88:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr89:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr90:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr91:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr92:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr93:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def fr94:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr95:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr96:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr97:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 10))
private noncomputable def fr98:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr99:FQ.R:=.eq (.v 6) (.k 32)
private noncomputable def fr100:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr101:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr102:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr103:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr104:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr105:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr106:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr107:FQ.R:=.le (.v 8) (.mul 4 (.k 0))
private noncomputable def fr108:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr109:FQ.R:=.le (.v 5) (.mul 4 (.k 0))
private noncomputable def fr110:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fr111:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 0)
private noncomputable def fr112:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr113:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr114:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def fr115:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def fr116:FQ.R:=.le (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5))
private noncomputable def fr117:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 11))
private noncomputable def fr118:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr119:FQ.R:=.le (.v 0) (.mul 4 (.k 0))
private noncomputable def fr120:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 8)
private noncomputable def fr121:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr122:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr123:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr124:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr125:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def fr126:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr127:FQ.R:=.le (.v 2) (.k 26)
private noncomputable def fr128:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 13))
private noncomputable def fr129:FQ.R:=.le (.v 8) (.k 3)
private noncomputable def fr130:FQ.R:=.le (.v 13) (.k 53)
private noncomputable def fr131:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def fr132:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr133:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr134:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 0)
private noncomputable def fr135:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 1))
private noncomputable def fr136:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 4)
private noncomputable def fr137:FQ.R:=.le (.v 2) (.k 23)
private noncomputable def fr138:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr139:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 0)
private noncomputable def fr140:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 11))
private noncomputable def fr141:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 7 (.v 0))) (.mul 2 (.v 10)))
private noncomputable def fr142:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 4)
private noncomputable def fr143:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr144:FQ.R:=.le (.v 5) (.mul 4 (.k 1))
private noncomputable def fr145:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 8)
private noncomputable def fr146:FQ.R:=.le (.v 3) (.k 26)
private noncomputable def fr147:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr148:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr149:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 4)))
private noncomputable def fr150:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def fr151:FQ.R:=.eq (.v 5) (.k 32)
private noncomputable def fr152:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr153:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def fr154:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr155:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr156:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr157:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr158:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 7 (.v 0))) (.mul 2 (.v 6)))
private noncomputable def fr159:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr160:FQ.R:=.le (.v 2) (.k 27)
private noncomputable def fr161:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 3)
private noncomputable def fr162:FQ.R:=.le (.v 3) (.mul 4 (.k 1))
private noncomputable def fr163:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 0)
private noncomputable def fr164:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 3))
private noncomputable def fr165:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr166:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr167:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 5)
private noncomputable def fr168:FQ.R:=.le (.v 2) (.k 25)
private noncomputable def fr169:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr170:FQ.R:=.le (.add (.k 25) (.k 1)) (.v 4)
private noncomputable def fr171:FQ.R:=.le (.v 8) (.mul 4 (.k 2))
private noncomputable def fr172:FQ.R:=.le (.add (.mul 4 (.k 2)) (.k 4)) (.v 0)
private noncomputable def fr173:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 5))
private noncomputable def fr174:FQ.R:=.le (.add (.mul 4 (.k 2)) (.k 4)) (.v 8)
private noncomputable def fr175:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr176:FQ.R:=.le (.v 3) (.k 27)
private noncomputable def fr177:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 7))
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr179:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr180:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr181:FQ.R:=.eq (.v 12) (.mul 3 (.k 32))
private noncomputable def fr182:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def fr183:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def fr184:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 184007914 (.sub (.v 0) (.v 1))) (.mul 121227999 (.v 1))) (.mul (-153895556) (.v 2))) (.mul 63818651 (.v 3))) (.mul 42353644 (.sub (.v 4) (.v 5)))) (.mul (-74781788) (.v 6))) (.mul (-61741178) (.sub (.v 7) (.v 5)))) (.mul 1846465 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17310661 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr185:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 184007914 (.sub (.v 0) (.v 1))) (.mul 121227999 (.v 1))) (.mul (-153895556) (.v 2))) (.mul 63818651 (.v 3))) (.mul 42353644 (.sub (.v 4) (.v 5)))) (.mul (-74781788) (.v 6))) (.mul (-61741178) (.sub (.v 7) (.v 5)))) (.mul 1846465 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17310661 (.v 11))) (.mul 91115891 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr186:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr187:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr188:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 242476704 (.sub (.v 0) (.v 1))) (.mul 121227999 (.v 1))) (.mul (-153895556) (.v 2))) (.mul 63818651 (.v 3))) (.mul 42353644 (.sub (.v 4) (.v 5)))) (.mul (-74781788) (.v 6))) (.mul (-61741178) (.sub (.v 7) (.v 5)))) (.mul 1846465 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17310661 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr189:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 242476704 (.sub (.v 0) (.v 1))) (.mul 121227999 (.v 1))) (.mul (-153895556) (.v 2))) (.mul 63818651 (.v 3))) (.mul 42353644 (.sub (.v 4) (.v 5)))) (.mul (-74781788) (.v 6))) (.mul (-61741178) (.sub (.v 7) (.v 5)))) (.mul 1846465 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17310661 (.v 11))) (.mul 91115891 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr110,fr111],[1,1]⟩,⟨[fr112,fr74],[1,1]⟩,⟨[fr74,fr119],[1,1]⟩,⟨[fr74,fr187],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr73,fr74,fr75],[1,1,1]⟩,⟨[fr73,fr134,fr135],[1,1,1]⟩,⟨[fr138,fr139,fr140],[1,1,1]⟩,⟨[fr73,fr111,fr135],[1,1,1]⟩,⟨[fr73,fr135,fr111],[1,1,1]⟩,⟨[fr73,fr163,fr164],[1,1,1]⟩,⟨[fr73,fr172,fr173],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr13,fr95,fr132,fr87],[2,1,1,3]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr59,fr60,fr61,fr62,fr63,fr64],[1,1,1,2,1,1]⟩,⟨[fr3,fr59,fr62,fr152,fr154,fr162],[4,1,2,1,3,2]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr61,fr34,fr93,fr94,fr95,fr96,fr97],[19,6,8,2,3,3,12]⟩,⟨[fr61,fr93,fr94,fr95,fr96,fr136,fr137],[7,8,2,3,3,6,12]⟩,⟨[fr61,fr93,fr94,fr95,fr96,fr142,fr117],[19,8,2,3,3,6,12]⟩,⟨[fr3,fr149,fr150,fr151,fr152,fr153,fr154],[4,2,1,2,1,2,3]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr13,fr98,fr99,fr95,fr100,fr96,fr101,fr102],[8,3,6,4,6,1,3,9]⟩,⟨[fr3,fr103,fr104,fr98,fr100,fr105],[3,3,1,2,1,2]⟩,⟨[fr3,fr103,fr104,fr98,fr109,fr105],[3,3,1,2,1,2]⟩,⟨[fr3,fr114,fr103,fr98,fr115,fr116,fr105,fr117],[12,2,8,(-1),2,4,3,3]⟩,⟨[fr13,fr98,fr99,fr95,fr101,fr96,fr143,fr144],[8,3,6,4,3,1,9,6]⟩,⟨[fr3,fr165,fr114,fr103,fr98,fr166,fr167,fr168],[5,3,6,2,(-5),1,5,9]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr2,fr57,fr28,fr3,fr67,fr68,fr69,fr70,fr71],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[fr2,fr57,fr28,fr3,fr67,fr68,fr69,fr70,fr72],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[fr121,fr122,fr123,fr124,fr125,fr95,fr126,fr127],[7,2,6,3,4,3,3,6]⟩,⟨[fr3,fr155,fr124,fr125,fr156,fr157,fr158,fr159,fr160],[14,14,5,8,4,2,2,12,10]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr2,fr3,fr49,fr50,fr51,fr52,fr53,fr54,fr55,fr56],[7,1,1,3,2,1,5,2,4,3]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12],[4,69242644,373307076,45453694,467667500,62781014,62778416,1299,7384561,299127152,7384561,(-129712576),20014771720]⟩,⟨[fr0,fr1,fr13,fr2,fr4,fr14,fr6,fr7,fr15,fr16,fr11,fr17],[1,17310661,89837492,30545755,121248705,5003692930,165258180,1846465,74781788,31390507,(-32428144),125559829]⟩,⟨[fr0,fr1,fr2,fr5,fr14,fr6,fr8,fr18,fr9,fr11,fr19,fr20,fr21],[1,17310661,751219491,121248705,5003692930,15694604,1846465,209260438,87991027,176832294,1846465,328023778,222469677]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr9,fr19,fr23],[1,17310661,32428144,62743791,30347193,118763340,32832558,5003692930,15694604,1846465,25215690,1846465,17137954]⟩,⟨[fr0,fr1,fr2,fr4,fr5,fr14,fr6,fr8,fr9,fr10,fr11,fr24,fr25],[6,103863966,469053226,656047556,71444674,30022157580,94167624,22440265,448690728,67893959,(-194568864),45453694,11361475]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr26,fr9,fr24,fr27],[5,86553305,162140720,416546679,100322103,559540792,147024836,25018464650,78473020,25043583,211768220,25043583,34275908]⟩,⟨[fr0,fr1,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr8,fr9,fr10,fr30],[2,34621322,2598,186653538,22725548,233833750,31389208,20046160928,10007385860,3692930,149566174,3692930,32429443]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr31,fr32],[1,17310661,74781788,93326769,15055704,116916875,19387534,10023080464,5003692930,1846465,67397227,21176822]⟩,⟨[fr184,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12],[4,69242644,233796136,45453694,233792340,62781014,62778416,1299,7384561,299127152,7384561,(-129712576),20014771720]⟩,⟨[fr184,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr15,fr16,fr11,fr17],[1,17310661,2165990,92003482,62779915,5003692930,169590160,1846465,76947778,29224517,(-34594134),125559829]⟩,⟨[fr184,fr1,fr2,fr5,fr14,fr6,fr8,fr18,fr9,fr11,fr19,fr20,fr21],[1,17310661,365529016,62779915,5003692930,15694604,1846465,92322858,87991027,59894714,1846465,152617408,105532097]⟩,⟨[fr184,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr9,fr19,fr23],[1,17310661,32428144,27866056,30347193,60294550,32832558,5003692930,15694604,1846465,25215690,1846465,17137954]⟩,⟨[fr184,fr1,fr2,fr4,fr5,fr14,fr6,fr8,fr9,fr10,fr11,fr24,fr25],[6,103863966,259786816,305234816,71444674,30022157580,94167624,22440265,448690728,67893959,(-194568864),45453694,11361475]⟩,⟨[fr184,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr26,fr11,fr24,fr27],[5,86553305,373908940,157450716,142675747,224843198,231732124,25018464650,78473020,67397227,211768220,67397227,76629552]⟩,⟨[fr184,fr1,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr8,fr9,fr10,fr30],[2,34621322,2598,116898068,22725548,116896170,31389208,20046160928,10007385860,3692930,149566174,3692930,32429443]⟩,⟨[fr184,fr1,fr22,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr31,fr32],[1,17310661,74781788,58449034,15055704,58448085,19387534,10023080464,5003692930,1846465,67397227,21176822]⟩,⟨[fr188,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12],[4,69242644,233796136,45453694,467667500,62781014,62778416,1299,7384561,299127152,7384561,(-129712576),20014771720]⟩,⟨[fr188,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr15,fr16,fr11,fr17],[1,17310661,2165990,92003482,121248705,5003692930,169590160,1846465,76947778,29224517,(-34594134),125559829]⟩,⟨[fr188,fr1,fr2,fr5,fr14,fr6,fr8,fr18,fr9,fr11,fr19,fr20,fr21],[1,17310661,716341756,121248705,5003692930,15694604,1846465,209260438,87991027,176832294,1846465,328023778,222469677]⟩,⟨[fr188,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr9,fr19,fr23],[1,17310661,32428144,27866056,30347193,118763340,32832558,5003692930,15694604,1846465,25215690,1846465,17137954]⟩,⟨[fr188,fr1,fr2,fr4,fr5,fr14,fr6,fr8,fr9,fr10,fr11,fr24,fr25],[6,103863966,259786816,656047556,71444674,30022157580,94167624,22440265,448690728,67893959,(-194568864),45453694,11361475]⟩,⟨[fr188,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr26,fr9,fr24,fr27],[5,86553305,162140720,242158004,100322103,559540792,147024836,25018464650,78473020,25043583,211768220,25043583,34275908]⟩,⟨[fr188,fr1,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr8,fr9,fr10,fr30],[2,34621322,2598,116898068,22725548,233833750,31389208,20046160928,10007385860,3692930,149566174,3692930,32429443]⟩,⟨[fr188,fr1,fr22,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr31,fr32],[1,17310661,74781788,58449034,15055704,116916875,19387534,10023080464,5003692930,1846465,67397227,21176822]⟩]
private theorem frk8:FQ.allOk 12 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr33,fr1,fr28,fr13,fr34,fr35,fr4,fr5,fr6,fr29,fr7,fr36,fr37],[8,138485288,130672824,203381002,91554851,8619481,731953998,238035642,80184643712,40029543440,14771720,400,238654820]⟩,⟨[fr33,fr22,fr2,fr5,fr6,fr29,fr7,fr38,fr36,fr39,fr40,fr41,fr42,fr43],[6,18444822,1701144408,320047546,60138482784,30022157580,11078790,103863966,511308950,320171782,203722342,614228348,(-203722342),332313935]⟩,⟨[fr33,fr28,fr13,fr4,fr6,fr29,fr44,fr7,fr38,fr36,fr39,fr42,fr45,fr46],[2,6977154,268147050,242497410,20683194698,10007385860,212344590,3692930,34621322,459310602,25691052,(-212344590),463464248,63818651]⟩,⟨[fr33,fr28,fr2,fr3,fr4,fr5,fr6,fr8,fr38,fr36,fr42,fr47,fr48,fr12],[2,32668206,194039398,26418478,160897128,108018760,31389208,3692930,34621322,27235562,3692930,44200109,76629552,10007385860]⟩,⟨[fr33,fr1,fr22,fr2,fr57,fr5,fr6,fr29,fr7,fr36,fr40,fr42,fr47,fr58],[2,34621322,1795738,259933962,4352536,4311124,20046160928,10007385860,3692930,238186386,119093143,(-119093143),59585616,153557087]⟩,⟨[fr33,fr22,fr2,fr5,fr6,fr29,fr7,fr39,fr40,fr41,fr42,fr47,fr65,fr66],[6,18444822,1701144408,320047546,60138482784,30022157580,11078790,320171782,203722342,614228348,(-203722342),332313935,(-511308950),(-103863966)]⟩,⟨[fr33,fr2,fr4,fr5,fr14,fr6,fr38,fr36,fr39,fr42,fr47,fr76,fr77,fr78],[4,689761944,209870616,275124204,20014771720,62778416,69242644,266816912,65336412,(-98787034),35313771,98787034,7385860,224346262]⟩,⟨[fr33,fr3,fr4,fr5,fr14,fr6,fr38,fr36,fr42,fr47,fr76,fr77,fr79,fr80],[16,987505416,2451413412,476071284,80059086880,251113664,276970576,704187764,(-213608194),362697879,213608194,29543440,261345648,794351606]⟩,⟨[fr33,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr38,fr42,fr47,fr81,fr25],[6,319352627,221128862,259750100,753433383,233808947,30022157580,94167624,51932133,103863966,51932133,42352994,221348009,40853343]⟩,⟨[fr33,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr38,fr36,fr47,fr81,fr27],[6,232799072,290371706,225128678,701501250,251119658,30022157580,94167624,103863966,103864266,59663705,134794454,11078790]⟩,⟨[fr33,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr38,fr36,fr42,fr47,fr82],[2,273850002,347298502,179677582,237526680,184648312,10007385860,31389208,3692930,34621322,333753770,(-149566174),120829661,153259104]⟩,⟨[fr33,fr1,fr28,fr4,fr6,fr8,fr39,fr83,fr42,fr84,fr85,fr86,fr87,fr12],[6,103863966,361908364,727492230,94167624,11078790,14912190,90480688,282520854,94167624,191455953,579789152,699194736,30022157580]⟩,⟨[fr33,fr1,fr28,fr13,fr4,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr88,fr12],[6,103863966,329736742,32171622,727492230,94167624,11078790,231732124,753358974,191455953,579789152,714106926,58162602,30022157580]⟩,⟨[fr33,fr1,fr89,fr4,fr14,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr90,fr91],[2,34621322,37355902,242497410,10007385860,31389208,3692930,80818666,228109877,63818651,132944990,238035642,23009781,90477091]⟩,⟨[fr33,fr1,fr13,fr4,fr14,fr6,fr7,fr42,fr85,fr86,fr87,fr88,fr90,fr92],[4,69242644,484911996,484994820,20014771720,62778416,7385860,254173089,127637302,508345978,476071284,6106862,248066227,182729815]⟩,⟨[fr33,fr1,fr28,fr13,fr2,fr4,fr6,fr7,fr42,fr106,fr85,fr86,fr107,fr12],[6,103863966,98004618,263903746,1139750066,727492230,94167624,11078790,289894726,463464248,191455953,579789152,289894726,30022157580]⟩,⟨[fr33,fr1,fr2,fr4,fr14,fr6,fr7,fr83,fr42,fr106,fr85,fr86,fr107,fr91],[2,34621322,38081730,242497410,10007385860,31389208,3692930,57808885,182090315,69029343,63818651,132944990,8663660,90477091]⟩,⟨[fr33,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr42,fr85,fr86,fr87,fr107,fr92],[2,34621322,496132454,242455998,242497410,10007385860,31389208,3692930,251119658,63818651,502239216,238035642,251119658,463464248]⟩,⟨[fr33,fr1,fr13,fr4,fr14,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr107,fr108],[18,311591898,755988350,2182476690,90066472740,282502872,33236370,695196372,2260076922,574367859,1739367456,2472057520,174487806,329736742]⟩,⟨[fr33,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr113,fr90],[18,311591898,1451184722,2182476690,90066472740,282502872,33236370,869684178,574367859,1739367456,1776861148,553944936,365459630,1024933114]⟩,⟨[fr33,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr113,fr108],[18,311591898,1451184722,2182476690,90066472740,282502872,33236370,869684178,574367859,1739367456,1776861148,553944936,1390392744,1024933114]⟩,⟨[fr33,fr1,fr28,fr4,fr14,fr6,fr8,fr39,fr42,fr85,fr86,fr87,fr113,fr118],[2,34621322,367448360,242497410,10007385860,31389208,3692930,4970730,127406294,63818651,254812488,109351548,123713364,92324156]⟩,⟨[fr33,fr1,fr28,fr4,fr14,fr6,fr8,fr39,fr42,fr85,fr86,fr87,fr113,fr120],[6,103863966,825372612,727492230,30022157580,94167624,11078790,199560502,289894726,191455953,579789152,51082176,463464248,184648312]⟩,⟨[fr33,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr90,fr113],[18,311591898,1451184722,2182476690,90066472740,282502872,33236370,869684178,574367859,1739367456,1776861148,553944936,1024933114,365459630]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr8,fr83,fr42,fr84,fr85,fr86,fr87,fr129,fr133],[6,103863966,727492230,30022157580,94167624,11078790,135217258,431642754,64343244,191455953,579789152,714106926,14912190,361908364]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr141,fr118],[50,865533050,6062435250,248761857102,784730200,92323250,92323250,525738941,1595466275,5133178560,6724419874,773528824,711394699,452403440]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr118,fr141],[50,865533050,6062435250,248761857102,784730200,92323250,92323250,525738941,1595466275,5133178560,6724419874,773528824,452403440,711394699]⟩,⟨[fr33,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr145],[54,934775694,2036232926,6547430070,270199418220,847508616,99709110,(-171732954),1390392744,1723103577,5218102368,7647904684,1220942350,271442064]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr8,fr39,fr83,fr42,fr85,fr86,fr87,fr25,fr146],[1,17310661,121248705,5003692930,15694604,9693767,85115154,68781051,216036920,77147871,156949586,33902667,7847302,90477091]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr8,fr42,fr86,fr87,fr76,fr147,fr141,fr131,fr148],[7,121174627,848740935,34783394512,109862228,12925255,(-111939370),261032906,833124747,62852246,62012379,121227999,446730557,176351100]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr26,fr39,fr42,fr84,fr85,fr86,fr87,fr27,fr148],[6,103863966,727492230,30022157580,94167624,169876591,195867571,(-169876591),184647113,191455953,398834970,518239355,180955381,271431273]⟩,⟨[fr33,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr141,fr161],[2,34621322,32668206,22731542,242497410,9944607444,31389208,3692930,3692930,18578307,132942592,238035642,31389208,90480688]⟩]
private theorem frk9:FQ.allOk 13 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr33,fr1,fr57,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr118,fr133],[10,173106610,24853650,1212487050,50036929300,156946040,18464650,18464650,247426728,319093255,1026635712,1165324560,90480688,748675174]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr39,fr85,fr86,fr87,fr169,fr170,fr141,fr156],[10,173106610,1212487050,49534689984,156946040,545557616,319093255,1004478132,644620594,18464650,57244318,251119658,382216586]⟩,⟨[fr33,fr1,fr57,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr170,fr133],[10,173106610,24853650,1212487050,50036929300,156946040,18464650,18464650,247426728,319093255,1026635712,1165324560,90480688,658194486]⟩,⟨[fr33,fr1,fr28,fr13,fr4,fr14,fr6,fr42,fr85,fr86,fr87,fr169,fr170,fr171],[2,34621322,32668206,242455998,242497410,10007385860,31389208,251119658,63818651,502239216,238035642,3692930,463464248,251119658]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr39,fr42,fr84,fr85,fr86,fr87,fr174,fr175,fr176],[1,17310661,121248705,5003692930,15694604,108042171,(-13233250),45854034,77147871,156949586,10975650,13233250,1846465,90477091]⟩,⟨[fr33,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr42,fr84,fr86,fr87,fr161,fr177],[3,51931983,118398857,190192627,363746115,15011078790,47083812,11732164,11732164,34698274,162257274,357053463,191455953,6192769]⟩,⟨[fr33,fr1,fr28,fr13,fr4,fr14,fr6,fr84,fr85,fr86,fr87,fr161,fr178],[1,17310661,55109171,24290329,121248705,5003692930,15694604,19387534,17598246,77550086,119017821,28622159,1846465]⟩,⟨[fr33,fr1,fr13,fr4,fr14,fr6,fr7,fr39,fr42,fr106,fr85,fr86,fr179,fr180],[6,103863966,361908364,727492230,30022157580,94167624,11078790,98004618,289894726,463464248,191455953,579789152,(-1237754684),289894726]⟩,⟨[fr33,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr42,fr106,fr65,fr66],[6,132624740,352239882,165464973,701501250,191455953,60138482784,30022157580,11078790,34620122,103860366,75130749,(-34624022),(-103863966)]⟩,⟨[fr33,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr42,fr106,fr181,fr182],[6,132624740,352239882,165464973,701501250,191455953,60138482784,30022157580,11078790,34620122,103860366,75130749,(-2700),34621322]⟩,⟨[fr33,fr28,fr13,fr2,fr4,fr5,fr6,fr29,fr7,fr38,fr83,fr42,fr106,fr183],[6,132624740,165464973,352239882,536036277,191455953,60138482784,30022157580,11078790,69239944,34620122,103860366,75130749,34624022]⟩,⟨[fr185,fr1,fr13,fr34,fr4,fr5,fr6,fr29,fr186,fr7,fr36,fr39,fr37],[2,34621322,87823197,5195281,61741179,63818651,20066009230,10007385860,19848302,3692930,100,52516508,59663705]⟩,⟨[fr185,fr2,fr89,fr3,fr5,fr6,fr29,fr7,fr38,fr36,fr39,fr41,fr42,fr43],[6,777367418,142179415,24004544,400684034,60138482784,30022157580,11078790,103863966,388223096,98004618,306513713,(-142179415),209228081]⟩,⟨[fr185,fr13,fr4,fr5,fr6,fr29,fr44,fr7,fr38,fr36,fr39,fr42,fr45,fr46],[2,212345888,94170672,31389158,20494859750,10007385860,149566274,3692930,34621322,333753970,32668206,(-149566274),306518458,32429493]⟩,⟨[fr185,fr28,fr2,fr3,fr4,fr5,fr6,fr8,fr38,fr36,fr42,fr47,fr48,fr12],[2,32668206,124283928,26418478,43959548,108018760,31389208,3692930,34621322,27235562,3692930,44200109,76629552,10007385860]⟩,⟨[fr185,fr1,fr2,fr5,fr6,fr29,fr7,fr36,fr40,fr42,fr47,fr48,fr133,fr58],[2,34621322,177120884,116896168,20046160928,10007385860,3692930,8663762,4331831,(-4331831),57409348,108232508,2556798,34443239]⟩,⟨[fr185,fr2,fr89,fr3,fr5,fr6,fr29,fr7,fr39,fr41,fr42,fr47,fr65,fr66],[6,777367418,142179415,24004544,400684034,60138482784,30022157580,11078790,98004618,306513713,(-142179415),209228081,(-388223096),(-103863966)]⟩,⟨[fr185,fr2,fr3,fr5,fr14,fr6,fr38,fr36,fr39,fr42,fr47,fr76,fr77,fr78],[12,1554734836,48009088,801368068,60044315160,188335248,207727932,776446192,196009236,(-284358830),111942449,284358830,22157580,613027426]⟩,⟨[fr185,fr22,fr13,fr4,fr14,fr6,fr38,fr36,fr47,fr77,fr79,fr80,fr87],[1,3053431,121227999,62779915,5003692930,15694604,17310661,17310711,30870589,1846465,19387534,125559829,153895556]⟩,⟨[fr185,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr38,fr42,fr47,fr81,fr25],[6,319352627,11862452,259750100,402620643,233808947,30022157580,94167624,51932133,103863966,51932133,42352994,221348009,40853343]⟩,⟨[fr185,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr38,fr36,fr47,fr81,fr27],[6,232799072,81105296,225128678,350688510,251119658,30022157580,94167624,103863966,103864266,59663705,134794454,11078790]⟩,⟨[fr185,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr38,fr36,fr42,fr47,fr82],[2,273850002,277543032,179677582,120589100,184648312,10007385860,31389208,3692930,34621322,333753770,(-149566174),120829661,153259104]⟩,⟨[fr185,fr1,fr28,fr4,fr6,fr8,fr39,fr83,fr42,fr84,fr85,fr86,fr87,fr12],[6,103863966,361908364,376679490,94167624,11078790,14912190,90480688,282520854,94167624,191455953,579789152,908461146,30022157580]⟩,⟨[fr185,fr1,fr28,fr13,fr4,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr88,fr12],[6,103863966,329736742,32171622,376679490,94167624,11078790,231732124,753358974,191455953,579789152,923373336,58162602,30022157580]⟩,⟨[fr185,fr1,fr89,fr4,fr14,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr90,fr91],[2,34621322,37355902,125559830,10007385860,31389208,3692930,80818666,228109877,63818651,132944990,307791112,23009781,90477091]⟩,⟨[fr185,fr1,fr13,fr4,fr14,fr6,fr7,fr42,fr85,fr86,fr87,fr88,fr90,fr92],[4,69242644,484911996,251119660,20014771720,62778416,7385860,254173089,127637302,508345978,615582224,6106862,248066227,182729815]⟩,⟨[fr185,fr1,fr28,fr13,fr2,fr4,fr6,fr7,fr42,fr106,fr85,fr86,fr107,fr12],[6,103863966,98004618,263903746,930483656,376679490,94167624,11078790,289894726,463464248,191455953,579789152,289894726,30022157580]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr7,fr83,fr42,fr106,fr85,fr86,fr87,fr107,fr91],[2,34621322,125559830,10007385860,31389208,3692930,57808885,182090315,69029343,63818651,132944990,31673740,8663660,90477091]⟩,⟨[fr185,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr42,fr85,fr86,fr87,fr107,fr92],[2,34621322,496132454,242455998,125559830,10007385860,31389208,3692930,251119658,63818651,502239216,307791112,251119658,463464248]⟩,⟨[fr185,fr1,fr13,fr4,fr14,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr107,fr108],[18,311591898,755988350,1130038470,90066472740,282502872,33236370,695196372,2260076922,574367859,1739367456,3099856750,174487806,329736742]⟩,⟨[fr185,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr113,fr90],[18,311591898,1451184722,1130038470,90066472740,282502872,33236370,869684178,574367859,1739367456,2404660378,553944936,365459630,1024933114]⟩,⟨[fr185,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr113,fr108],[18,311591898,1451184722,1130038470,90066472740,282502872,33236370,869684178,574367859,1739367456,2404660378,553944936,1390392744,1024933114]⟩]
private theorem frk10:FQ.allOk 13 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr185,fr1,fr28,fr4,fr14,fr6,fr8,fr39,fr42,fr85,fr86,fr87,fr113,fr118],[2,34621322,367448360,125559830,10007385860,31389208,3692930,4970730,127406294,63818651,254812488,179107018,123713364,92324156]⟩,⟨[fr185,fr1,fr28,fr4,fr14,fr6,fr8,fr39,fr42,fr85,fr86,fr87,fr113,fr120],[6,103863966,825372612,376679490,30022157580,94167624,11078790,199560502,289894726,191455953,579789152,260348586,463464248,184648312]⟩,⟨[fr185,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr90,fr113],[18,311591898,1451184722,1130038470,90066472740,282502872,33236370,869684178,574367859,1739367456,2404660378,553944936,1024933114,365459630]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr8,fr83,fr42,fr84,fr85,fr86,fr87,fr129,fr133],[6,103863966,376679490,30022157580,94167624,11078790,135217258,431642754,64343244,191455953,579789152,923373336,14912190,361908364]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr141,fr118],[50,865533050,3138995750,248761857102,784730200,92323250,92323250,525738941,1595466275,5133178560,8468306624,773528824,711394699,452403440]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr118,fr141],[50,865533050,3138995750,248761857102,784730200,92323250,92323250,525738941,1595466275,5133178560,8468306624,773528824,452403440,711394699]⟩,⟨[fr185,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr145],[54,934775694,2036232926,3390115410,270199418220,847508616,99709110,(-171732954),1390392744,1723103577,5218102368,9531302374,1220942350,271442064]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr8,fr39,fr83,fr42,fr85,fr86,fr87,fr25,fr146],[1,17310661,62779915,5003692930,15694604,9693767,85115154,68781051,216036920,77147871,156949586,68780402,7847302,90477091]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr8,fr42,fr86,fr87,fr76,fr147,fr141,fr131,fr148],[7,121174627,439459405,34783394512,109862228,12925255,(-111939370),261032906,1077268892,62852246,62012379,121227999,446730557,176351100]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr26,fr39,fr42,fr84,fr85,fr86,fr87,fr27,fr148],[6,103863966,376679490,30022157580,94167624,169876591,195867571,(-169876591),184647113,191455953,398834970,727505765,180955381,271431273]⟩,⟨[fr185,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr141,fr161],[2,34621322,32668206,22731542,125559830,9944607444,31389208,3692930,3692930,18578307,132942592,307791112,31389208,90480688]⟩,⟨[fr185,fr1,fr57,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr118,fr133],[10,173106610,24853650,627799150,50036929300,156946040,18464650,18464650,247426728,319093255,1026635712,1514101910,90480688,748675174]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr39,fr85,fr86,fr87,fr169,fr170,fr141,fr156],[10,173106610,627799150,49534689984,156946040,545557616,319093255,1004478132,993397944,18464650,57244318,251119658,382216586]⟩,⟨[fr185,fr1,fr57,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr170,fr133],[10,173106610,24853650,627799150,50036929300,156946040,18464650,18464650,247426728,319093255,1026635712,1514101910,90480688,658194486]⟩,⟨[fr185,fr1,fr28,fr13,fr4,fr14,fr6,fr42,fr85,fr86,fr87,fr169,fr170,fr171],[2,34621322,32668206,242455998,125559830,10007385860,31389208,251119658,63818651,502239216,307791112,3692930,463464248,251119658]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr39,fr42,fr84,fr85,fr86,fr87,fr174,fr175,fr176],[1,17310661,62779915,5003692930,15694604,108042171,(-13233250),45854034,77147871,156949586,45853385,13233250,1846465,90477091]⟩,⟨[fr185,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr42,fr84,fr86,fr87,fr161,fr177],[3,51931983,118398857,190192627,188339745,15011078790,47083812,11732164,11732164,34698274,162257274,461686668,191455953,6192769]⟩,⟨[fr185,fr1,fr28,fr13,fr4,fr14,fr6,fr84,fr85,fr86,fr87,fr161,fr178],[1,17310661,55109171,24290329,62779915,5003692930,15694604,19387534,17598246,77550086,153895556,28622159,1846465]⟩,⟨[fr185,fr1,fr13,fr4,fr14,fr6,fr7,fr39,fr42,fr106,fr85,fr86,fr179,fr180],[6,103863966,361908364,376679490,30022157580,94167624,11078790,98004618,289894726,463464248,191455953,579789152,(-1028488274),289894726]⟩,⟨[fr185,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr42,fr106,fr65,fr66],[6,132624740,142973472,165464973,350688510,191455953,60138482784,30022157580,11078790,34620122,103860366,75130749,(-34624022),(-103863966)]⟩,⟨[fr185,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr42,fr106,fr181,fr182],[6,132624740,142973472,165464973,350688510,191455953,60138482784,30022157580,11078790,34620122,103860366,75130749,(-2700),34621322]⟩,⟨[fr185,fr28,fr13,fr2,fr4,fr5,fr6,fr29,fr7,fr38,fr83,fr42,fr106,fr183],[6,132624740,165464973,142973472,185223537,191455953,60138482784,30022157580,11078790,69239944,34620122,103860366,75130749,34624022]⟩,⟨[fr189,fr1,fr13,fr34,fr4,fr5,fr6,fr29,fr186,fr7,fr36,fr39,fr37],[2,34621322,87823197,5195281,178678759,63818651,20066009230,10007385860,19848302,3692930,100,52516508,59663705]⟩,⟨[fr189,fr22,fr2,fr5,fr6,fr29,fr7,fr38,fr36,fr39,fr40,fr41,fr42,fr43],[6,18444822,1491877998,320047546,60138482784,30022157580,11078790,103863966,511308950,320171782,203722342,614228348,(-203722342),332313935]⟩,⟨[fr189,fr13,fr4,fr5,fr6,fr29,fr44,fr7,fr38,fr36,fr39,fr42,fr45,fr46],[2,212345888,211108252,31389158,20494859750,10007385860,149566274,3692930,34621322,333753970,32668206,(-149566274),306518458,32429493]⟩,⟨[fr189,fr28,fr2,fr3,fr4,fr5,fr6,fr8,fr38,fr36,fr42,fr47,fr48,fr12],[2,32668206,124283928,26418478,160897128,108018760,31389208,3692930,34621322,27235562,3692930,44200109,76629552,10007385860]⟩,⟨[fr189,fr1,fr22,fr2,fr57,fr5,fr6,fr29,fr7,fr36,fr40,fr42,fr47,fr58],[2,34621322,1795738,190178492,4352536,4311124,20046160928,10007385860,3692930,238186386,119093143,(-119093143),59585616,153557087]⟩,⟨[fr189,fr22,fr2,fr5,fr6,fr29,fr7,fr39,fr40,fr41,fr42,fr47,fr65,fr66],[6,18444822,1491877998,320047546,60138482784,30022157580,11078790,320171782,203722342,614228348,(-203722342),332313935,(-511308950),(-103863966)]⟩,⟨[fr189,fr2,fr4,fr5,fr14,fr6,fr38,fr36,fr39,fr42,fr47,fr76,fr77,fr78],[4,550251004,209870616,275124204,20014771720,62778416,69242644,266816912,65336412,(-98787034),35313771,98787034,7385860,224346262]⟩,⟨[fr189,fr22,fr13,fr4,fr14,fr6,fr38,fr36,fr47,fr77,fr79,fr80,fr87],[1,3053431,121227999,121248705,5003692930,15694604,17310661,17310711,30870589,1846465,19387534,125559829,153895556]⟩,⟨[fr189,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr38,fr42,fr47,fr81,fr25],[6,319352627,11862452,259750100,753433383,233808947,30022157580,94167624,51932133,103863966,51932133,42352994,221348009,40853343]⟩,⟨[fr189,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr38,fr36,fr47,fr81,fr27],[6,232799072,81105296,225128678,701501250,251119658,30022157580,94167624,103863966,103864266,59663705,134794454,11078790]⟩]
private theorem frk11:FQ.allOk 13 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr189,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr38,fr36,fr42,fr47,fr82],[2,273850002,277543032,179677582,237526680,184648312,10007385860,31389208,3692930,34621322,333753770,(-149566174),120829661,153259104]⟩,⟨[fr189,fr1,fr28,fr4,fr6,fr8,fr39,fr83,fr42,fr84,fr85,fr86,fr87,fr12],[6,103863966,361908364,727492230,94167624,11078790,14912190,90480688,282520854,94167624,191455953,579789152,908461146,30022157580]⟩,⟨[fr189,fr1,fr28,fr13,fr4,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr88,fr12],[6,103863966,329736742,32171622,727492230,94167624,11078790,231732124,753358974,191455953,579789152,923373336,58162602,30022157580]⟩,⟨[fr189,fr1,fr89,fr4,fr14,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr90,fr91],[2,34621322,37355902,242497410,10007385860,31389208,3692930,80818666,228109877,63818651,132944990,307791112,23009781,90477091]⟩,⟨[fr189,fr1,fr13,fr4,fr14,fr6,fr7,fr42,fr85,fr86,fr87,fr88,fr90,fr92],[4,69242644,484911996,484994820,20014771720,62778416,7385860,254173089,127637302,508345978,615582224,6106862,248066227,182729815]⟩,⟨[fr189,fr1,fr28,fr13,fr2,fr4,fr6,fr7,fr42,fr106,fr85,fr86,fr107,fr12],[6,103863966,98004618,263903746,930483656,727492230,94167624,11078790,289894726,463464248,191455953,579789152,289894726,30022157580]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr7,fr83,fr42,fr106,fr85,fr86,fr87,fr107,fr91],[2,34621322,242497410,10007385860,31389208,3692930,57808885,182090315,69029343,63818651,132944990,31673740,8663660,90477091]⟩,⟨[fr189,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr42,fr85,fr86,fr87,fr107,fr92],[2,34621322,496132454,242455998,242497410,10007385860,31389208,3692930,251119658,63818651,502239216,307791112,251119658,463464248]⟩,⟨[fr189,fr1,fr13,fr4,fr14,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr107,fr108],[18,311591898,755988350,2182476690,90066472740,282502872,33236370,695196372,2260076922,574367859,1739367456,3099856750,174487806,329736742]⟩,⟨[fr189,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr113,fr90],[18,311591898,1451184722,2182476690,90066472740,282502872,33236370,869684178,574367859,1739367456,2404660378,553944936,365459630,1024933114]⟩,⟨[fr189,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr113,fr108],[18,311591898,1451184722,2182476690,90066472740,282502872,33236370,869684178,574367859,1739367456,2404660378,553944936,1390392744,1024933114]⟩,⟨[fr189,fr1,fr28,fr4,fr14,fr6,fr8,fr39,fr42,fr85,fr86,fr87,fr113,fr118],[2,34621322,367448360,242497410,10007385860,31389208,3692930,4970730,127406294,63818651,254812488,179107018,123713364,92324156]⟩,⟨[fr189,fr1,fr28,fr4,fr14,fr6,fr8,fr39,fr42,fr85,fr86,fr87,fr113,fr120],[6,103863966,825372612,727492230,30022157580,94167624,11078790,199560502,289894726,191455953,579789152,260348586,463464248,184648312]⟩,⟨[fr189,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr90,fr113],[18,311591898,1451184722,2182476690,90066472740,282502872,33236370,869684178,574367859,1739367456,2404660378,553944936,1024933114,365459630]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr8,fr83,fr42,fr84,fr85,fr86,fr87,fr129,fr133],[6,103863966,727492230,30022157580,94167624,11078790,135217258,431642754,64343244,191455953,579789152,923373336,14912190,361908364]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr141,fr118],[50,865533050,6062435250,248761857102,784730200,92323250,92323250,525738941,1595466275,5133178560,8468306624,773528824,711394699,452403440]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr118,fr141],[50,865533050,6062435250,248761857102,784730200,92323250,92323250,525738941,1595466275,5133178560,8468306624,773528824,452403440,711394699]⟩,⟨[fr189,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr145],[54,934775694,2036232926,6547430070,270199418220,847508616,99709110,(-171732954),1390392744,1723103577,5218102368,9531302374,1220942350,271442064]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr8,fr39,fr83,fr42,fr85,fr86,fr87,fr25,fr146],[1,17310661,121248705,5003692930,15694604,9693767,85115154,68781051,216036920,77147871,156949586,68780402,7847302,90477091]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr8,fr42,fr86,fr87,fr76,fr147,fr141,fr131,fr148],[7,121174627,848740935,34783394512,109862228,12925255,(-111939370),261032906,1077268892,62852246,62012379,121227999,446730557,176351100]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr26,fr39,fr42,fr84,fr85,fr86,fr87,fr27,fr148],[6,103863966,727492230,30022157580,94167624,169876591,195867571,(-169876591),184647113,191455953,398834970,727505765,180955381,271431273]⟩,⟨[fr189,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr141,fr161],[2,34621322,32668206,22731542,242497410,9944607444,31389208,3692930,3692930,18578307,132942592,307791112,31389208,90480688]⟩,⟨[fr189,fr1,fr57,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr118,fr133],[10,173106610,24853650,1212487050,50036929300,156946040,18464650,18464650,247426728,319093255,1026635712,1514101910,90480688,748675174]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr39,fr85,fr86,fr87,fr169,fr170,fr141,fr156],[10,173106610,1212487050,49534689984,156946040,545557616,319093255,1004478132,993397944,18464650,57244318,251119658,382216586]⟩,⟨[fr189,fr1,fr57,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr170,fr133],[10,173106610,24853650,1212487050,50036929300,156946040,18464650,18464650,247426728,319093255,1026635712,1514101910,90480688,658194486]⟩,⟨[fr189,fr1,fr28,fr13,fr4,fr14,fr6,fr42,fr85,fr86,fr87,fr169,fr170,fr171],[2,34621322,32668206,242455998,242497410,10007385860,31389208,251119658,63818651,502239216,307791112,3692930,463464248,251119658]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr39,fr42,fr84,fr85,fr86,fr87,fr174,fr175,fr176],[1,17310661,121248705,5003692930,15694604,108042171,(-13233250),45854034,77147871,156949586,45853385,13233250,1846465,90477091]⟩,⟨[fr189,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr42,fr84,fr86,fr87,fr161,fr177],[3,51931983,118398857,190192627,363746115,15011078790,47083812,11732164,11732164,34698274,162257274,461686668,191455953,6192769]⟩,⟨[fr189,fr1,fr28,fr13,fr4,fr14,fr6,fr84,fr85,fr86,fr87,fr161,fr178],[1,17310661,55109171,24290329,121248705,5003692930,15694604,19387534,17598246,77550086,153895556,28622159,1846465]⟩,⟨[fr189,fr1,fr13,fr4,fr14,fr6,fr7,fr39,fr42,fr106,fr85,fr86,fr179,fr180],[6,103863966,361908364,727492230,30022157580,94167624,11078790,98004618,289894726,463464248,191455953,579789152,(-1028488274),289894726]⟩,⟨[fr189,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr42,fr106,fr65,fr66],[6,132624740,142973472,165464973,701501250,191455953,60138482784,30022157580,11078790,34620122,103860366,75130749,(-34624022),(-103863966)]⟩,⟨[fr189,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr42,fr106,fr181,fr182],[6,132624740,142973472,165464973,701501250,191455953,60138482784,30022157580,11078790,34620122,103860366,75130749,(-2700),34621322]⟩]
private theorem frk12:FQ.allOk 13 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr189,fr28,fr13,fr2,fr4,fr5,fr6,fr29,fr7,fr38,fr83,fr42,fr106,fr183],[6,132624740,165464973,142973472,536036277,191455953,60138482784,30022157580,11078790,69239944,34620122,103860366,75130749,34624022]⟩]
private theorem frk13:FQ.allOk 13 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr33,fr1,fr22,fr4,fr14,fr6,fr8,fr83,fr42,fr86,fr87,fr128,fr129,fr130,fr131],[1,17310661,177701890,121248705,5003692930,15694604,1846465,36565967,177042158,207820398,234318801,5765049,123148282,11530098,294420611]⟩,⟨[fr185,fr1,fr22,fr4,fr14,fr6,fr8,fr83,fr42,fr86,fr87,fr128,fr129,fr130,fr131],[1,17310661,177701890,62779915,5003692930,15694604,1846465,36565967,177042158,207820398,269196536,5765049,123148282,11530098,294420611]⟩,⟨[fr189,fr1,fr22,fr4,fr14,fr6,fr8,fr83,fr42,fr86,fr87,fr128,fr129,fr130,fr131],[1,17310661,177701890,121248705,5003692930,15694604,1846465,36565967,177042158,207820398,269196536,5765049,123148282,11530098,294420611]⟩]
private theorem frk14:FQ.allOk 14 frc14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem peakE32den0x66:EvenRules53 32 ⟨242476704,121227999,-119017821,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 0 ζ h.q.hc h.q.hv.1 h.b0 h.bi h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 2 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay erz d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 6 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.so un ut yn hg hw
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
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 1 ζ h.q.he.2 h.q.hv.1 h.so un ut yn cm hg ie la hw high.eq d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 2 ζ h.q.he.1 h.q.hi h.bi un ut av yn cm hg ie high.eq d1x0 d2x0
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 3 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ay cm hg high.eq d0x0 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 h.b0 h.so ie high.eq d0x0 d1x0 d2x0 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.so un ut yn hg la high.eq d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 high.eq d1x0 d2x0 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 5 ζ h.q.he.2 h.q.hv.1 h.so un ut yn ie la hw high.eq d0x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d2x1 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 6 ζ h.q.hv.1 h.bi h.so h.pay.pole.1 un cm hg ie high.eq d0x0 d2x1 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 7 ζ h.b0 h.bi h.so h.pay.pole.1 un cm hg high.eq d0x0 d2x1 d3x0 d4x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 8 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm high.eq d0x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 9 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un cm hg d0x0 d4x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 10 ζ h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm hg high.eq d0x0 d2x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 11 ζ h.q.hc h.q.he.1 h.bi un ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d0x0 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 13 ζ h.q.hc h.q.ha h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d3x0 d5x1 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.he.2 h.q.ha hg lm d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.hi high.eq d1x0 d2x0 d3x0 d5x1 d5x2 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 15 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi un yn high.eq high.w2 d0x0 d1x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 16 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un yn lm high.eq high.w2 d0x0 d1x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 19 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 20 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 21 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 21 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 22 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d4x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 23 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 0 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d1x0 d2x0 d3x3 d6x0 d7x0 d8x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 24 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 ay d6x0 d7x0
         ·rcases step53 r (23) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 hg lm d2x0 d4x1 d6x0 d8x0
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 25 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 25 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 hg lm d2x0 d4x1 d5x0 d7x0
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 26 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.hi high.eq d1x0 d2x0 d3x2 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 27 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d8x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 28 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 29 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 30 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 0 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 1 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 2 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 4 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 28 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 29 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 30 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 0 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 1 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 2 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 4 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 7 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq high.w2 d0x0 d1x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 8 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 9 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 10 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn cm lm high.eq high.w2 d1x1
theorem peakE32den1x66:EvenRules53 32 ⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 8 ζ h.q.hc h.q.hv.1 h.b0 h.bi h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 10 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay erz d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 14 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 11 ζ h.q.hc h.q.hi h.q.hr h.bi h.so un ut ue yn hg ie hw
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
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 12 ζ h.q.hv.1 h.q.ha h.b0 h.so un ut yn cm hg ie hw high.eq d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 13 ζ h.q.hi h.bi h.so un ut av yn cm hg ie high.eq d1x0 d2x0
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 14 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ay cm hg high.eq d0x0 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 h.b0 h.so ie high.eq d0x0 d1x0 d2x0 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 15 ζ h.q.hc h.q.hv.1 h.so un ut yn hg la high.eq d0x0 d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 high.eq d1x0 d2x0 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 16 ζ h.q.hv.1 h.q.ha h.b0 h.so un ut yn ie hw high.eq d0x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d2x1 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 17 ζ h.q.hv.1 h.b0 h.so h.pay.pole.1 un cm hg ie high.eq d0x0 d2x1 d3x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 18 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 un cm hg d0x0 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d2x1 d6x1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 19 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm high.eq d0x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 20 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un cm hg d0x0 d4x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 21 ζ h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm hg high.eq d0x0 d2x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 22 ζ h.q.hc h.q.he.1 h.bi un ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 23 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d0x0 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 24 ζ h.q.hc h.q.ha h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 25 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d3x0 d5x1 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.he.2 h.q.ha hg lm d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.hi high.eq d1x0 d2x0 d3x0 d5x1 d5x2 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 26 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi un yn high.eq high.w2 d0x0 d1x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 27 ζ h.q.hc h.bi h.pay.pole.1 un yn lm high.eq high.w2 d0x0 d1x0 d2x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 29 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 30 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 31 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 1 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d4x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 1 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d1x0 d2x0 d3x3 d6x0 d7x0 d8x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 3 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 ay d6x0 d7x0
         ·rcases step53 r (23) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 hg lm d2x0 d4x1 d6x0 d8x0
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 4 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 4 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 hg lm d2x0 d4x1 d5x0 d7x0
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 5 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.hi high.eq d1x0 d2x0 d3x2 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d8x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 7 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 8 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 9 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 12 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 13 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 15 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 7 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 8 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 9 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 12 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 13 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 15 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq high.w2 d0x0 d1x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 19 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 20 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 21 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn cm lm high.eq high.w2 d1x1
theorem peakE32den2x66:EvenRules53 32 ⟨242476704,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 16 ζ h.q.hc h.q.hv.1 h.b0 h.bi h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 18 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 19 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay erz d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 22 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 23 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 22 ζ h.q.hc h.q.hi h.q.hr h.bi h.so un ut ue yn hg ie hw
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
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 23 ζ h.q.he.2 h.q.hv.1 h.so un ut yn cm hg ie la hw high.eq d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 24 ζ h.q.hi h.bi h.so un ut av yn cm hg ie high.eq d1x0 d2x0
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 25 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ay cm hg high.eq d0x0 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 h.b0 h.so ie high.eq d0x0 d1x0 d2x0 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 26 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.so un ut yn hg la high.eq d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 high.eq d1x0 d2x0 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 27 ζ h.q.he.2 h.q.hv.1 h.so un ut yn ie la hw high.eq d0x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d2x1 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 28 ζ h.q.hv.1 h.bi h.so h.pay.pole.1 un cm hg ie high.eq d0x0 d2x1 d3x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 29 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 un cm hg d0x0 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d2x1 d6x1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 30 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm high.eq d0x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 31 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un cm hg d0x0 d4x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 0 ζ h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm hg high.eq d0x0 d2x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 1 ζ h.q.hc h.q.he.1 h.bi un ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d0x0 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 3 ζ h.q.hc h.q.ha h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d3x0 d5x1 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.he.2 h.q.ha hg lm d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.hi high.eq d1x0 d2x0 d3x0 d5x1 d5x2 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi un yn high.eq high.w2 d0x0 d1x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 6 ζ h.q.hc h.bi h.pay.pole.1 un yn lm high.eq high.w2 d0x0 d1x0 d2x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 8 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 9 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 10 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 11 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 11 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 12 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d4x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 2 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d1x0 d2x0 d3x3 d6x0 d7x0 d8x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 14 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 ay d6x0 d7x0
         ·rcases step53 r (23) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 hg lm d2x0 d4x1 d6x0 d8x0
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 15 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 15 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 hg lm d2x0 d4x1 d5x0 d7x0
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 16 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.hi high.eq d1x0 d2x0 d3x2 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d8x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 18 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 19 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 20 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 22 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 23 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 24 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 25 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 26 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 27 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 18 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 19 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 20 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 22 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 23 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 24 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 25 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 26 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 27 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 29 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq high.w2 d0x0 d1x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 30 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 31 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn cm lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
