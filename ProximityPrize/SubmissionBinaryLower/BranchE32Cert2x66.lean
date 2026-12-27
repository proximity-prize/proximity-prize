import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 500000450 (.sub (.v 0) (.v 1))) (.mul 338353210 (.v 1))) (.mul (-413396877) (.v 2))) (.mul 170975940 (.v 3))) (.mul 117119327 (.sub (.v 4) (.v 5)))) (.mul (-243099613) (.v 6))) (.mul (-166231801) (.sub (.v 7) (.v 5)))) (.mul 13307648 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 44368934 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr8:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr14:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr16:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr17:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr18:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr19:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr20:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr21:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr22:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr24:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr25:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fr26:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr27:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def fr28:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr29:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr30:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 4)
private noncomputable def fr31:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr32:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr34:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr35:FQ.R:=.le (.k 32) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr36:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fr37:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 500000450 (.sub (.v 0) (.v 1))) (.mul 338353210 (.v 1))) (.mul (-413396877) (.v 2))) (.mul 170975940 (.v 3))) (.mul 117119327 (.sub (.v 4) (.v 5)))) (.mul (-243099613) (.v 6))) (.mul (-166231801) (.sub (.v 7) (.v 5)))) (.mul 13307648 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 44368934 (.v 11))) (.mul 220602186 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr38:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr39:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr40:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def fr41:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr42:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr43:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def fr44:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr45:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr46:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr47:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr48:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr49:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr50:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr51:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr52:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr53:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr54:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def fr55:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr56:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def fr57:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 32 (.k 2))
private noncomputable def fr58:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr59:FQ.R:=.le (.sub (.v 12) (.k 32)) (.v 11)
private noncomputable def fr60:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr61:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr62:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr63:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr64:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def fr65:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr66:FQ.R:=.eq (.v 12) (.k 32)
private noncomputable def fr67:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr68:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr69:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 1))
private noncomputable def fr70:FQ.R:=.le (.v 7) (.k 38)
private noncomputable def fr71:FQ.R:=.le (.mul 32 (.add (.k 1) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr72:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 2))
private noncomputable def fr73:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 12))
private noncomputable def fr74:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr75:FQ.R:=.eq (.v 8) (.k 32)
private noncomputable def fr76:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr77:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 6)
private noncomputable def fr78:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr79:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr80:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr81:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr82:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr83:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def fr84:FQ.R:=.le (.v 2) (.k 21)
private noncomputable def fr85:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr86:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr87:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fr88:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr89:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr90:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr91:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fr92:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr93:FQ.R:=.le (.v 3) (.k 19)
private noncomputable def fr94:FQ.R:=.le (.add (.k 19) (.k 1)) (.v 3)
private noncomputable def fr95:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr96:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr98:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr99:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def fr100:FQ.R:=.le (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 6))
private noncomputable def fr101:FQ.R:=.le (.v 2) (.k 26)
private noncomputable def fr102:FQ.R:=.le (.k 32) (.v 4)
private noncomputable def fr103:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr104:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr105:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr106:FQ.R:=.le (.v 2) (.k 43)
private noncomputable def fr107:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def fr108:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 7)
private noncomputable def fr109:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr110:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr111:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr112:FQ.R:=.le (.v 8) (.k 3)
private noncomputable def fr113:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr114:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 0)
private noncomputable def fr115:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 1))
private noncomputable def fr116:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr117:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def fr118:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr119:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr120:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 4)
private noncomputable def fr121:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 11))
private noncomputable def fr122:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr123:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr124:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def fr125:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr126:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def fr127:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 1))
private noncomputable def fr128:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr129:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr130:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def fr131:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr132:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr133:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr134:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 1))
private noncomputable def fr135:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr136:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr137:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr138:FQ.R:=.eq (.v 6) (.k 32)
private noncomputable def fr139:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr140:FQ.R:=.le (.v 7) (.k 45)
private noncomputable def fr141:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr142:FQ.R:=.le (.add (.k 45) (.k 1)) (.v 7)
private noncomputable def fr143:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr144:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr145:FQ.R:=.eq (.v 12) (.mul 2 (.k 32))
private noncomputable def fr146:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fr147:FQ.R:=.eq (.v 12) (.mul 3 (.k 32))
private noncomputable def fr148:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def fr149:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def fr150:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 500000450 (.sub (.v 0) (.v 1))) (.mul 391308685 (.v 1))) (.mul (-499999900) (.v 2))) (.mul 193693297 (.v 3))) (.mul 154320520 (.sub (.v 4) (.v 5)))) (.mul (-348013218) (.v 6))) (.mul (-195069341) (.sub (.v 7) (.v 5)))) (.mul 20374585 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 36911204 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr151:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr152:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr153:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def fr154:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def fr155:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def fr156:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr157:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 500000450 (.sub (.v 0) (.v 1))) (.mul 391308685 (.v 1))) (.mul (-499999900) (.v 2))) (.mul 193693297 (.v 3))) (.mul 154320520 (.sub (.v 4) (.v 5)))) (.mul (-348013218) (.v 6))) (.mul (-195069341) (.sub (.v 7) (.v 5)))) (.mul 20374585 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 36911204 (.v 11))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 3476224 (.v 12))) (.k 0)
private noncomputable def fr158:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr159:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.neg (.k 1)))
private noncomputable def fr160:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr161:FQ.R:=.le (.mul 32 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr162:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr163:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr164:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 0))
private noncomputable def fr165:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr166:FQ.R:=.le (.v 4) (.add (.v 3) (.v 0))
private noncomputable def fr167:FQ.R:=.le (.mul 32 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fr168:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def fr169:FQ.R:=.le (.v 7) (.k 3)
private noncomputable def fr170:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 7)
private noncomputable def fr171:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def fr172:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1))
private noncomputable def fr173:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr174:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr175:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr176:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr177:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 32 (.k 0))
private noncomputable def fr178:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr179:FQ.R:=.le (.mul 32 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr180:FQ.R:=.le (.v 2) (.k 3)
private noncomputable def fr181:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fr182:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def fr183:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def fr184:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 2))
private noncomputable def fr185:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr186:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr187:FQ.R:=.le (.v 4) (.k 64)
private noncomputable def fr188:FQ.R:=.eq (.v 5) (.mul 3 (.k 32))
private noncomputable def fr189:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 31))
private noncomputable def fr190:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr191:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr192:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr193:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr194:FQ.R:=.eq (.v 6) (.mul 3 (.k 32))
private noncomputable def fr195:FQ.R:=.le (.v 2) (.k 64)
private noncomputable def fr196:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr197:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr198:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 4)
private noncomputable def fr199:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 7))
private noncomputable def fr200:FQ.R:=.le (.mul 32 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr201:FQ.R:=.eq (.v 8) (.mul 3 (.k 32))
private noncomputable def fr202:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fr203:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 32))
private noncomputable def fr204:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 32 (.k 7))
private noncomputable def fr205:FQ.R:=.eq (.v 7) (.mul 3 (.k 32))
private noncomputable def fr206:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 3)
private noncomputable def fr207:FQ.R:=.le (.v 2) (.k 63)
private noncomputable def fr208:FQ.R:=.le (.mul 32 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr209:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 32))
private noncomputable def fr210:FQ.R:=.le (.add (.k 63) (.k 1)) (.v 3)
private noncomputable def fr211:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr212:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr213:FQ.R:=.le (.v 3) (.k 64)
private noncomputable def fr214:FQ.R:=.le (.v 6) (.k 129)
private noncomputable def fr215:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 1)
private noncomputable def fr216:FQ.R:=.le (.v 2) (.k 129)
private noncomputable def fr217:FQ.R:=.le (.v 0) (.k 63)
private noncomputable def fr218:FQ.R:=.le (.mul 32 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr219:FQ.R:=.le (.v 7) (.k 129)
private noncomputable def fr220:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 4)
private noncomputable def fr221:FQ.R:=.le (.v 2) (.k 65)
private noncomputable def fr222:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr223:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 0)
private noncomputable def fr224:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 32))
private noncomputable def fr225:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr226:FQ.R:=.le (.v 7) (.k 130)
private noncomputable def fr227:FQ.R:=.le (.add (.k 130) (.k 1)) (.v 7)
private noncomputable def fr228:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr229:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 32))
private noncomputable def fr230:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 285267800 (.sub (.v 0) (.v 1))) (.mul 132620323 (.v 1))) (.mul (-143324356) (.v 2))) (.mul 72449621 (.v 3))) (.mul 46318817 (.sub (.v 4) (.v 5)))) (.mul (-117511566) (.v 6))) (.mul (-69160102) (.sub (.v 7) (.v 5)))) (.mul 11106749 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 19552365 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr231:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fr232:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 285267800 (.sub (.v 0) (.v 1))) (.mul 132620323 (.v 1))) (.mul (-143324356) (.v 2))) (.mul 72449621 (.v 3))) (.mul 46318817 (.sub (.v 4) (.v 5)))) (.mul (-117511566) (.v 6))) (.mul (-69160102) (.sub (.v 7) (.v 5)))) (.mul 11106749 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 19552365 (.v 11))) (.mul 116883530 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr233:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr234:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 7)
private noncomputable def fr235:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr236:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def fr237:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr238:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 32 (.k 2))
private noncomputable def fr239:FQ.R:=.le (.v 4) (.k 26)
private noncomputable def fr240:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 4)
private noncomputable def fr241:FQ.R:=.eq (.v 0) (.k 1)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr95,fr89],[1,1]⟩,⟨[fr89,fr241],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr88,fr89,fr90],[1,1,1]⟩,⟨[fr88,fr114,fr115],[1,1,1]⟩,⟨[fr222,fr223,fr224],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr2,fr110,fr111,fr42],[2,1,1,3]⟩,⟨[fr215,fr216,fr217,fr218],[2,2,2,1]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr151,fr176,fr177,fr165,fr155],[2,1,1,3,2]⟩,⟨[fr2,fr110,fr195,fr119,fr196],[2,1,3,1,3]⟩]
private theorem frk3:FQ.allOk 4 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr23,fr102,fr103,fr104,fr105,fr106],[1,4,(-2),1,1,3]⟩,⟨[fr151,fr152,fr153,fr154,fr155],[1,2,2,1,1]⟩,⟨[fr23,fr136,fr166,fr42,fr167],[2,2,2,2,1]⟩,⟨[fr23,fr136,fr166,fr168,fr167],[2,2,2,2,1]⟩,⟨[fr136,fr166,fr168,fr178,fr167],[2,2,2,(-2),1]⟩,⟨[fr136,fr166,fr180,fr178,fr167],[2,2,2,(-2),1]⟩]
private theorem frk4:FQ.allOk 5 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr116,fr117,fr118,fr110,fr119,fr120,fr121],[19,8,2,3,3,6,12]⟩,⟨[fr116,fr23,fr136,fr38,fr118,fr188,fr189],[5,3,3,3,1,(-4),6]⟩]
private theorem frk5:FQ.allOk 6 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr23,fr136,fr79,fr137,fr138,fr85,fr139,fr101],[10,4,6,2,8,5,2,10]⟩,⟨[fr116,fr6,fr191,fr192,fr193,fr194,fr119,fr189],[80,24,7,(-3),3,(-34),12,51]⟩,⟨[fr23,fr136,fr131,fr191,fr192,fr194,fr195,fr197],[6,1,5,2,3,(-2),3,3]⟩,⟨[fr23,fr136,fr131,fr191,fr192,fr194,fr220,fr221],[3,2,1,1,3,2,3,3]⟩,⟨[fr116,fr136,fr192,fr193,fr178,fr228,fr194,fr229],[3,1,(-1),1,(-5),(-1),(-2),3]⟩]
private theorem frk6:FQ.allOk 7 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr23,fr79,fr80,fr81,fr82,fr83,fr21,fr84,fr85],[5,5,1,1,3,6,1,6,3]⟩,⟨[fr23,fr79,fr80,fr83,fr99,fr100,fr85,fr101],[12,8,2,4,2,4,3,6]⟩,⟨[fr2,fr130,fr131,fr132,fr83,fr133,fr134,fr135],[3,2,1,1,2,1,2,3]⟩,⟨[fr23,fr79,fr80,fr205,fr206,fr100,fr207,fr208],[3,2,1,2,1,1,2,1]⟩,⟨[fr3,fr51,fr23,fr235,fr236,fr237,fr99,fr238,fr239],[7,3,1,1,6,(-3),3,1,5]⟩]
private theorem frk7:FQ.allOk 8 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr50,fr3,fr51,fr52,fr23,fr53,fr54,fr55,fr56,fr57],[5,7,3,3,1,1,6,(-3),5,1]⟩,⟨[fr3,fr23,fr53,fr74,fr55,fr75,fr76,fr57,fr77,fr78],[7,1,1,3,5,10,5,1,8,3]⟩,⟨[fr23,fr124,fr79,fr125,fr126,fr82,fr75,fr85,fr127,fr101],[3,1,3,1,4,2,4,2,1,4]⟩,⟨[fr50,fr3,fr51,fr23,fr53,fr55,fr201,fr202,fr203,fr204],[5,7,3,1,1,(-3),(-6),3,5,1]⟩,⟨[fr50,fr3,fr23,fr53,fr55,fr201,fr202,fr212,fr213,fr95],[2,11,3,3,(-2),(-4),1,1,6,7]⟩,⟨[fr50,fr3,fr23,fr53,fr55,fr201,fr212,fr163,fr214,fr204],[4,2,1,1,(-2),(-4),2,1,1,1]⟩]
private theorem frk8:FQ.allOk 9 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12],[2,88737868,47286592,325587314,278298826,44995654,44994356,649,26614647,486199226,26614647,(-251960572),10053230592]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr13,fr6,fr7,fr14,fr15,fr11,fr16],[1,44368934,293357556,72802349,161647240,5026615296,508696404,13307648,243099613,44995654,(-125980286),337207741]⟩,⟨[fr0,fr1,fr3,fr5,fr13,fr6,fr8,fr17,fr9,fr11,fr18,fr19,fr20],[1,44368934,1058283077,161647240,5026615296,22497178,13307648,264991178,280049908,139010892,13307648,441091535,301941473]⟩,⟨[fr0,fr1,fr21,fr2,fr3,fr4,fr5,fr13,fr6,fr8,fr11,fr18,fr22],[3,133106802,472890280,367259444,55409741,161041627,323900093,15079845888,67491534,39922944,94949422,39922944,256408559]⟩,⟨[fr0,fr1,fr3,fr23,fr5,fr13,fr6,fr8,fr17,fr11,fr24,fr25,fr26],[1,44368934,820502820,86052781,247700021,5026615296,22497178,13307648,243099613,342322170,437098038,225202843,419199970]⟩,⟨[fr0,fr1,fr2,fr4,fr13,fr6,fr8,fr17,fr9,fr11,fr25,fr27,fr28],[1,44368934,240858295,161647240,5026615296,22497178,13307648,72802349,170297264,(-17373111),6653824,29151002,153602829]⟩,⟨[fr0,fr1,fr2,fr4,fr5,fr13,fr6,fr8,fr17,fr10,fr11,fr29,fr30],[2,88737868,573638796,238145848,85148632,10053230592,44994356,209484793,486199226,209484793,(-171654616),182869497,405893270]⟩,⟨[fr0,fr1,fr21,fr2,fr3,fr4,fr5,fr13,fr6,fr31,fr11,fr24,fr32],[5,221844670,1215498065,441160034,434227647,182933192,625303008,25133076480,112485890,189870319,585596635,189870319,256408559]⟩,⟨[fr0,fr1,fr33,fr2,fr3,fr4,fr5,fr6,fr34,fr8,fr9,fr10,fr35],[1,44368934,1298,23642647,162793657,139150062,22497178,10075727770,5026615296,13307648,243100911,13307648,62990792]⟩,⟨[fr0,fr1,fr21,fr3,fr23,fr4,fr5,fr6,fr34,fr7,fr15,fr36],[6,266213604,1458597678,217280666,301547658,597015616,674415482,60454366620,30159691776,79845888,379740638,351357981]⟩,⟨[fr150,fr1,fr2,fr3,fr4,fr5,fr7,fr8,fr14,fr9,fr10,fr11,fr12],[2,73822408,5092693,392055468,217382931,599,474,40748696,349,696026087,40748696,(-387385396),10081498340]⟩,⟨[fr150,fr1,fr2,fr3,fr4,fr13,fr6,fr7,fr14,fr15,fr11,fr16],[1,36911204,391308086,196026536,108691765,5040749170,696026087,20374585,348013218,599,(-193692698),388762638]⟩,⟨[fr150,fr1,fr3,fr5,fr13,fr34,fr8,fr17,fr9,fr11,fr18,fr19,fr20],[2,73822408,1747285016,217383530,10081497991,349,40749170,394016692,741867002,6631296,40749170,657241486,439857258]⟩,⟨[fr150,fr1,fr21,fr2,fr23,fr5,fr13,fr34,fr8,fr17,fr11,fr18,fr22],[6,221467224,1298406132,842569358,84625516,736776106,30244493973,1047,122247510,52894976,189144920,122247510,736778200]⟩,⟨[fr150,fr1,fr2,fr4,fr5,fr13,fr34,fr8,fr17,fr10,fr11,fr22,fr29],[4,147644816,1010182790,101433394,333333666,20162995982,698,277524777,666664936,277524777,(-108105856),725387936,196026437]⟩,⟨[fr150,fr1,fr21,fr2,fr3,fr23,fr5,fr13,fr34,fr11,fr22,fr32],[2,73822408,518348986,222475624,36700568,41791562,259175092,10081497991,349,130963590,177677450,40749170]⟩,⟨[fr150,fr1,fr33,fr2,fr3,fr4,fr6,fr34,fr7,fr8,fr9,fr10,fr35],[2,73822408,1198,5092094,392055468,217383530,20162995982,10081498340,349,40748821,696027634,40748821,193693297]⟩,⟨[fr150,fr1,fr21,fr2,fr3,fr4,fr5,fr6,fr34,fr7,fr156,fr36],[1,36911204,348013218,43294868,196027734,67942944,40748821,10081497991,5040749170,20374585,266516175,77160260]⟩,⟨[fr230,fr1,fr3,fr4,fr5,fr6,fr7,fr8,fr17,fr9,fr10,fr11,fr12],[2,39104730,199572992,298464106,6830848,1255574,2787637,19425861,11147952,223875180,19425861,(-131237546),10044426996]⟩,⟨[fr230,fr1,fr2,fr3,fr4,fr13,fr6,fr7,fr14,fr15,fr11,fr16],[1,19552365,131363451,91698776,152647477,5022213498,235650919,11106749,117511566,1256872,(-71192749),141609723]⟩,⟨[fr230,fr1,fr3,fr5,fr13,fr6,fr8,fr17,fr9,fr11,fr18,fr19,fr20],[1,19552365,1000710289,152647477,5022213498,627787,11106749,292931333,120256702,221738584,11106749,447696159,295676469]⟩,⟨[fr230,fr1,fr21,fr3,fr23,fr4,fr5,fr13,fr6,fr8,fr11,fr18,fr22],[3,58657095,223915085,92038828,136855021,464294478,130502974,15066640494,1883361,33320247,10336838,33320247,128619613]⟩,⟨[fr230,fr1,fr23,fr4,fr5,fr13,fr6,fr8,fr17,fr11,fr25,fr76,fr22],[4,78209460,503240306,1013740479,100089735,20088853992,2511148,44426996,172938484,(-89619014),22213498,221742691,297107780]⟩,⟨[fr230,fr1,fr3,fr4,fr5,fr13,fr6,fr8,fr17,fr11,fr25,fr231,fr29],[2,39104730,948901976,55163065,250131889,10044426996,1255574,525453804,235023132,355364536,262726902,992630025,503240306]⟩,⟨[fr230,fr1,fr21,fr3,fr23,fr4,fr5,fr13,fr6,fr11,fr231,fr32],[1,19552365,117511566,94212520,13851885,107115143,59384219,5022213498,627787,46318817,36542934,11106749]⟩,⟨[fr230,fr1,fr33,fr3,fr51,fr4,fr5,fr6,fr34,fr8,fr9,fr10,fr35],[2,39104730,2596,205148266,16723226,304039380,1255574,20090109566,10044426996,22213498,235025728,22213498,71194047]⟩,⟨[fr230,fr1,fr21,fr3,fr23,fr4,fr5,fr6,fr34,fr7,fr15,fr36],[2,39104730,235023132,90977216,27703770,238592242,94406482,20090109566,10044426996,22213498,48723912,46318817]⟩]
private theorem frk9:FQ.allOk 12 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr37,fr1,fr2,fr38,fr4,fr5,fr39,fr6,fr34,fr7,fr40,fr41,fr42],[1,44368934,86633439,13878069,76159270,85487970,22497427,10075727770,5026615296,13307648,50,80743831,71444997]⟩,⟨[fr37,fr1,fr21,fr2,fr4,fr13,fr6,fr7,fr40,fr43,fr44,fr45,fr46],[1,44368934,22497427,338353210,161647240,5026615296,22497178,13307648,50,161487662,413396877,117119327,166231801]⟩,⟨[fr37,fr1,fr21,fr2,fr4,fr6,fr34,fr47,fr7,fr40,fr41,fr48,fr20],[1,44368934,71609901,172121409,161647240,10489124647,5026615296,413396877,13307648,50,166231801,170975940,49112474]⟩,⟨[fr37,fr1,fr2,fr4,fr5,fr6,fr34,fr47,fr7,fr40,fr49,fr41,fr22],[1,44368934,100511508,76159270,85487970,10133294698,5026615296,57566928,13307648,50,13878069,80743831,36375496]⟩,⟨[fr37,fr21,fr3,fr58,fr4,fr6,fr34,fr7,fr59,fr40,fr60,fr61,fr62,fr63],[1,410726757,935434087,1145469,161647240,10075727770,5026615296,13307648,44368934,45896276,381823,337207741,388611153,85487970]⟩,⟨[fr37,fr1,fr33,fr2,fr4,fr5,fr6,fr8,fr60,fr64,fr65,fr66,fr42,fr12],[3,133106802,188916278,299823261,228477810,256463910,67491534,39922944,67436183,242231493,188972376,214718104,214334991,15079845888]⟩,⟨[fr37,fr1,fr3,fr58,fr23,fr5,fr6,fr34,fr7,fr40,fr67,fr68,fr64,fr69],[6,266213604,1339642922,195181039,120107168,820021484,60454366620,30159691776,79845888,660331502,134984562,511606091,(-330165601),442078226]⟩,⟨[fr37,fr1,fr21,fr2,fr58,fr4,fr6,fr34,fr7,fr40,fr64,fr42,fr70,fr71],[1,44368934,22497427,338353210,288095267,161647240,10075727770,5026615296,13307648,576190584,(-288095267),413396877,625303008,85487970]⟩,⟨[fr37,fr1,fr21,fr3,fr51,fr23,fr6,fr34,fr7,fr40,fr67,fr64,fr72,fr73],[2,88737868,143219802,870867274,348830064,351121002,20151455540,10053230592,26615296,674415582,337207741,(-337207741),166231801,435432689]⟩,⟨[fr37,fr1,fr21,fr2,fr4,fr6,fr34,fr7,fr64,fr66,fr42,fr86,fr87,fr72],[1,44368934,22497427,338353210,161647240,10075727770,5026615296,13307648,24556237,49112424,413396877,24556237,312651504,70837782]⟩,⟨[fr37,fr1,fr33,fr2,fr4,fr6,fr34,fr7,fr64,fr65,fr66,fr42,fr86,fr63],[1,44368934,602805581,338353210,161647240,10075727770,5026615296,13307648,337207741,625303008,674415432,413396877,337207741,85487970]⟩,⟨[fr37,fr1,fr21,fr3,fr23,fr5,fr13,fr6,fr40,fr64,fr91,fr92,fr72,fr93],[6,266213604,134984562,1519622338,30117460,1000000900,30159691776,134983068,705326356,(-352663028),352663028,79845888,175026467,624093226]⟩,⟨[fr37,fr1,fr21,fr2,fr4,fr5,fr13,fr6,fr8,fr64,fr66,fr42,fr72,fr94],[2,88737868,44994854,586717708,278300124,44994356,10053230592,44994356,26615296,26615296,53230492,646816330,130426975,512817118]⟩,⟨[fr37,fr1,fr2,fr4,fr13,fr6,fr64,fr66,fr42,fr91,fr96,fr92,fr63,fr97],[3,133106802,553196104,484941720,15079845888,67491534,386320215,772640280,1009258868,238982793,230931763,39922944,256463910,394371245]⟩,⟨[fr37,fr1,fr2,fr4,fr13,fr6,fr64,fr66,fr42,fr91,fr96,fr92,fr63,fr98],[3,133106802,553196104,484941720,15079845888,67491534,386320215,772640280,1009258868,238982793,625303008,39922944,256463910,394371245]⟩,⟨[fr37,fr1,fr33,fr2,fr4,fr13,fr6,fr64,fr66,fr42,fr96,fr92,fr107,fr108],[1,44368934,211741227,104114556,161647240,5026615296,22497178,117119327,234238604,296277550,117119327,13307648,170975940,68006853]⟩,⟨[fr37,fr1,fr21,fr2,fr3,fr23,fr5,fr13,fr6,fr8,fr40,fr64,fr109,fr72],[1,44368934,535314545,176100357,445817512,117258497,278905737,5026615296,22497178,13307648,486201872,(-243100911),256408559,193417767]⟩,⟨[fr37,fr1,fr2,fr4,fr13,fr6,fr64,fr66,fr42,fr91,fr92,fr63,fr97,fr96],[3,133106802,553196104,484941720,15079845888,67491534,386320215,772640280,1009258868,238982793,39922944,256463910,394371245,230931763]⟩,⟨[fr37,fr1,fr2,fr4,fr13,fr6,fr64,fr65,fr66,fr42,fr92,fr63,fr112,fr113],[1,44368934,338353210,161647240,5026615296,22497178,337207741,625303008,674415432,413396877,13307648,85487970,337207741,602805581]⟩,⟨[fr37,fr1,fr2,fr4,fr13,fr6,fr8,fr64,fr122,fr66,fr42,fr63,fr98,fr123],[15,665534010,1710251263,2424708600,75399229440,337457670,199614720,199614720,971700279,4286029806,6947680409,1282319550,746727254,634242609]⟩,⟨[fr37,fr1,fr4,fr13,fr6,fr60,fr64,fr66,fr42,fr91,fr92,fr128,fr129,fr107],[12,532427208,1939766880,60319383552,269966136,1353412840,2903986559,394321158,4960762524,247047014,159691776,909204947,1992648663,2051711280]⟩,⟨[fr37,fr1,fr4,fr13,fr6,fr31,fr49,fr64,fr122,fr66,fr42,fr63,fr32,fr129],[4,177475736,646588960,20106461184,89988712,219767021,215185145,(-219767021),313719597,815344146,1438402363,341951880,272997613,322264341]⟩,⟨[fr37,fr1,fr33,fr2,fr4,fr13,fr6,fr40,fr42,fr32,fr123,fr107,fr140],[1,44368934,94621900,338353210,161647240,5026615296,22497178,50,413396877,13307648,117119327,170975940,166231801]⟩,⟨[fr37,fr1,fr4,fr13,fr6,fr8,fr64,fr122,fr66,fr42,fr141,fr107,fr142,fr73],[19,843009746,3071297560,95505690624,427446382,252845312,252845312,1230918726,5429364578,7717481983,137058680,3248542860,3249034723,2445562379]⟩,⟨[fr37,fr1,fr33,fr2,fr4,fr13,fr6,fr8,fr64,fr122,fr66,fr42,fr63,fr143],[5,221844670,746727254,72265585,808236200,25133076480,112485890,66538240,66538240,323900093,1428676602,2066984385,427439850,211414203]⟩,⟨[fr37,fr1,fr21,fr2,fr4,fr5,fr13,fr6,fr7,fr40,fr64,fr44,fr144,fr72],[5,221844670,112487135,441160034,182933192,625303008,25133076480,112485890,66538240,379740888,(-189870319),(-434227647),(-189870319),197863158]⟩,⟨[fr37,fr1,fr2,fr4,fr13,fr6,fr7,fr49,fr64,fr65,fr66,fr44,fr144,fr63],[1,44368934,941158791,161647240,5026615296,22497178,13307648,602805581,337207741,625303008,674415432,(-189408704),337207741,85487970]⟩,⟨[fr37,fr33,fr2,fr4,fr5,fr6,fr34,fr7,fr31,fr60,fr64,fr61,fr145,fr146],[8,12393131,619010525,609274160,683903760,80605822160,40212922368,180518171,74056987,192372547,503060654,142889994,(-118320752),(-354951472)]⟩,⟨[fr37,fr33,fr2,fr4,fr5,fr6,fr34,fr7,fr31,fr60,fr64,fr61,fr147,fr148],[24,37179393,1857031575,1827822480,2051711280,241817466480,120638767104,541554513,222170961,577117641,1509181962,428669982,(-10784),354951472]⟩,⟨[fr37,fr2,fr3,fr4,fr5,fr6,fr34,fr7,fr59,fr60,fr67,fr64,fr61,fr149],[1,82779448,43225059,72305279,81633979,10075727770,5026615296,13307648,29578840,18643436,3853991,52076317,28667514,14790094]⟩,⟨[fr157,fr1,fr21,fr2,fr158,fr4,fr5,fr6,fr34,fr7,fr40,fr42,fr159],[1,36911204,348013168,43294868,266516175,67942944,40748821,10081497991,5040749170,20374585,3476224,337004616,77160260]⟩,⟨[fr157,fr1,fr3,fr23,fr5,fr6,fr34,fr160,fr7,fr40,fr26,fr95,fr161],[1,36911204,1055048056,280070224,388761989,10429511159,5040749170,348013168,20374585,3476224,777523329,1014298685,96846324]⟩]
private theorem frk10:FQ.allOk 13 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr157,fr1,fr21,fr3,fr51,fr23,fr5,fr39,fr6,fr34,fr7,fr40,fr162],[1,36911204,193692648,365485037,85207573,86377576,195069341,154320520,10081497991,5040749170,20374585,3476224,196445385]⟩,⟨[fr157,fr1,fr21,fr4,fr5,fr6,fr34,fr7,fr40,fr42,fr163,fr164,fr165],[1,36911204,348013168,67942944,40748821,10081497991,5040749170,20374585,3476224,337004616,309811043,77160260,266516175]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr6,fr34,fr7,fr40,fr42,fr28,fr20,fr164],[2,73822408,777523978,782617370,217383530,20162995982,10081498340,40749170,6952448,999999800,777525276,81497642,195069341]⟩,⟨[fr157,fr1,fr21,fr3,fr23,fr5,fr6,fr34,fr7,fr40,fr22,fr116,fr169],[3,110733612,581077944,500002100,173925155,500000450,30244493973,15122247510,61123755,10428672,462961560,418921009,85207573]⟩,⟨[fr157,fr1,fr21,fr23,fr5,fr6,fr34,fr7,fr40,fr41,fr42,fr116,fr170],[3,110733612,1044039504,19604635,345679930,30244493973,15122247510,61123755,10428672,462961560,117279980,110279969,223433467]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr6,fr34,fr7,fr40,fr41,fr42,fr171,fr172],[1,36911204,388761989,196239344,108691765,10081497991,5040749170,20374585,3476224,195069341,499999900,193693297,40748821]⟩,⟨[fr157,fr1,fr21,fr3,fr23,fr5,fr6,fr34,fr7,fr40,fr41,fr43,fr173],[2,73822408,472592869,219724636,87547579,304931109,20162995982,10081498340,40749170,6952448,85207573,222475624,223433467]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr13,fr7,fr40,fr44,fr45,fr46,fr174,fr116],[1,36911204,348013168,391308685,108691765,5040749170,20374585,3476224,499999900,154320520,195069341,349,196445385]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr13,fr7,fr40,fr44,fr45,fr174,fr175,fr171],[1,36911204,348013168,391308685,108691765,5040749170,20374585,3476224,499999900,154320520,349,195069341,193693297]⟩,⟨[fr157,fr1,fr21,fr51,fr23,fr5,fr13,fr7,fr40,fr43,fr44,fr174,fr22],[1,36911204,193692648,85207573,86377576,195069341,5040749170,20374585,3476224,196445385,(-365485037),349,154320520]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr6,fr34,fr47,fr7,fr40,fr48,fr20,fr164],[2,73822408,777523978,782617370,217383530,21162995782,10081498340,999999800,40749170,6952448,777525276,81497642,195069341]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr6,fr34,fr47,fr7,fr40,fr41,fr20,fr179],[2,73822408,777523978,5092094,217383530,21162995782,10081498340,999999800,40749170,6952448,777525276,81497642,193693297]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr5,fr6,fr34,fr7,fr40,fr41,fr48,fr42],[1,36911204,348013168,155490523,67942944,40748821,10081497991,5040749170,20374585,3476224,154320520,112195655,337004616]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr13,fr7,fr40,fr48,fr44,fr46,fr174,fr164],[1,36911204,348013168,391308685,108691765,5040749170,20374585,3476224,266516175,499999900,40748821,349,77160260]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr6,fr34,fr47,fr7,fr40,fr181,fr172,fr164],[2,73822408,777523978,782617370,217383530,21162995782,10081498340,999999800,40749170,6952448,777525276,81497642,195069341]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr6,fr34,fr47,fr7,fr40,fr41,fr172,fr179],[2,73822408,777523978,5092094,217383530,21162995782,10081498340,999999800,40749170,6952448,777525276,81497642,193693297]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr5,fr6,fr34,fr7,fr40,fr41,fr181,fr42],[1,36911204,348013168,155490523,67942944,40748821,10081497991,5040749170,20374585,3476224,154320520,112195655,337004616]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr13,fr7,fr40,fr173,fr182,fr44,fr46,fr174],[1,36911204,193692648,391308685,108691765,5040749170,20374585,3476224,154320520,196445385,499999900,195069341,349]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr6,fr34,fr47,fr7,fr40,fr41,fr183,fr184],[1,36911204,388761989,196239344,108691765,10581497891,5040749170,499999900,20374585,3476224,195069341,193693297,40748821]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr5,fr6,fr34,fr47,fr7,fr40,fr41,fr185],[2,73822408,583830681,198785391,23690233,193693297,20388222594,10081498340,225226612,40749170,6952448,196445385,112195655]⟩,⟨[fr157,fr21,fr3,fr58,fr4,fr6,fr34,fr7,fr59,fr40,fr60,fr61,fr62,fr63],[6,4690608232,6330303912,15276282,652150590,60488987946,30244495020,122247510,221467224,262692944,5092094,2332575828,2607621318,581079891]⟩,⟨[fr157,fr1,fr21,fr3,fr58,fr23,fr5,fr6,fr34,fr7,fr40,fr64,fr72,fr73],[6,221467224,2667424778,1000004200,667426872,347850310,1000000900,60488987946,30244495020,122247510,1355711088,(-667426872),418921009,579345770]⟩,⟨[fr157,fr1,fr21,fr2,fr23,fr5,fr6,fr34,fr8,fr64,fr42,fr66,fr72,fr143],[6,221467224,1351300808,789674382,84625516,736776106,60488987946,30244495020,122247510,122247510,52894976,223637676,155696215,736778200]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr6,fr34,fr8,fr64,fr122,fr42,fr65,fr66,fr63],[10,369112040,1269799872,229206320,1086917650,100814979910,50407491700,203745850,203745850,736776106,4999999000,736779596,3319833884,968466485]⟩,⟨[fr157,fr21,fr2,fr23,fr5,fr6,fr34,fr7,fr60,fr67,fr64,fr42,fr145,fr146],[12,3334484626,661679814,194445567,825572817,120977975892,60488990040,244495020,505086425,336586965,1178672310,1351359672,(-147650216),(-442934448)]⟩,⟨[fr157,fr21,fr23,fr5,fr186,fr7,fr60,fr67,fr64,fr42,fr147,fr148,fr187,fr12],[18,4340047823,787927164,742100412,2094,366742530,923049940,1001139261,1768008465,2027037414,(-661689310),221467224,992521815,90733485060]⟩,⟨[fr157,fr3,fr23,fr13,fr34,fr7,fr49,fr60,fr67,fr61,fr147,fr148,fr187,fr190],[6,2176397694,510009192,30244493973,1047,122247510,494732910,193693297,581079891,589336155,(-943275348),73822408,3222947702,1808038730]⟩,⟨[fr157,fr21,fr2,fr4,fr5,fr186,fr8,fr60,fr64,fr42,fr147,fr148,fr198,fr12],[18,5797147681,2155808955,213212097,1743239673,2094,366742530,467089343,1768008465,2027037414,1162153078,221467224,1743241767,90733485060]⟩,⟨[fr157,fr21,fr2,fr3,fr23,fr5,fr6,fr34,fr7,fr67,fr64,fr147,fr148,fr199],[6,1768259598,27788052,536527584,551800566,564312336,60488987946,30244495020,122247510,319819410,(-319819410),(-808140980),73822408,303051855]⟩,⟨[fr157,fr21,fr2,fr4,fr6,fr34,fr7,fr64,fr42,fr147,fr148,fr198,fr86,fr200],[6,2088079008,2347852110,652150590,60488987946,30244495020,122247510,2332575828,2999999400,4496649496,73822408,4420658730,2332575828,581079891]⟩,⟨[fr157,fr21,fr4,fr13,fr34,fr64,fr42,fr147,fr148,fr91,fr96,fr92,fr209,fr210],[6,1165665897,652150590,30244493973,1047,(-3510009),1826073345,(-175522178),73822408,1177436064,1173926055,122247510,1425438999,1162159782]⟩,⟨[fr157,fr21,fr2,fr4,fr5,fr13,fr34,fr8,fr64,fr42,fr147,fr148,fr96,fr211],[12,1612728111,1437207366,142141398,1162159782,60488987946,2094,244495020,711583665,884271027,1086163010,147644816,467088645,1629252615]⟩]
private theorem frk11:FQ.allOk 13 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr157,fr21,fr4,fr13,fr34,fr42,fr147,fr148,fr198,fr92,fr163,fr219,fr210],[6,2088079008,652150590,30244493973,1047,2999999400,(-168502160),73822408,925923120,122247510,2347852110,1170416046,1162159782]⟩,⟨[fr157,fr21,fr3,fr51,fr23,fr5,fr13,fr34,fr8,fr64,fr147,fr148,fr213,fr211],[6,1039908378,1337177652,144502908,396017946,1048168536,30244493973,1047,122247510,122247510,75992860,73822408,934177290,1048170630]⟩,⟨[fr157,fr21,fr13,fr34,fr60,fr64,fr42,fr147,fr148,fr91,fr92,fr206,fr209,fr110],[6,4991744342,30244493973,1047,1000000900,1170416046,2999999400,(-1827673668),73822408,1829586654,122247510,1162159782,3903666234,652150590]⟩,⟨[fr157,fr21,fr4,fr13,fr34,fr60,fr64,fr42,fr147,fr148,fr92,fr206,fr209,fr225],[6,1942433252,1829586654,30244493973,1047,390138682,1170416046,2999999400,611775204,73822408,122247510,1162159782,244492926,1177436064]⟩,⟨[fr157,fr21,fr2,fr4,fr13,fr34,fr8,fr64,fr42,fr147,fr148,fr206,fr211,fr226],[6,1039908378,2347852110,652150590,30244493973,1047,122247510,122247510,2999999400,75992860,73822408,1162159782,1048170630,1048168536]⟩,⟨[fr157,fr21,fr4,fr5,fr13,fr34,fr8,fr64,fr122,fr42,fr147,fr148,fr206,fr227],[24,6255974772,533324715,2075277645,120977975892,4188,488990040,488990040,1048170630,3698887020,4496653960,295289632,498083838,3123456651]⟩,⟨[fr157,fr21,fr2,fr23,fr5,fr6,fr34,fr7,fr59,fr60,fr67,fr64,fr42,fr149],[12,3334484626,661679814,194445567,825572817,120977975892,60488990040,244495020,295284232,505086425,336586965,1178672310,1351359672,147650216]⟩,⟨[fr157,fr21,fr2,fr23,fr5,fr13,fr7,fr59,fr40,fr64,fr44,fr144,fr174,fr72],[2,696026336,115869154,77327052,294710582,10081498340,40749170,73822408,293987796,(-106606470),(-178842528),(-106606470),698,101017285]⟩,⟨[fr157,fr1,fr21,fr2,fr4,fr13,fr7,fr64,fr61,fr44,fr144,fr174,fr63,fr66],[6,221467224,2088079008,874299200,652150590,30244495020,122247510,859022918,1473552910,(-2894212240),859022918,2094,581079891,1697188492]⟩,⟨[fr157,fr21,fr2,fr4,fr5,fr13,fr7,fr64,fr61,fr44,fr144,fr174,fr145,fr146],[6,2088079008,680605903,71070699,581079891,30244495020,122247510,84249730,505086425,(-1344665864),84249730,2094,(-73825108),(-221467224)]⟩,⟨[fr157,fr21,fr2,fr4,fr5,fr13,fr7,fr64,fr44,fr144,fr174,fr147,fr148,fr211],[6,572819733,1185692328,71070699,581079891,30244495020,122247510,589336155,675679836,589336155,2094,1010170150,73822408,1515259275]⟩,⟨[fr157,fr21,fr2,fr4,fr5,fr13,fr7,fr59,fr64,fr61,fr44,fr144,fr174,fr149],[6,2088079008,680605903,71070699,581079891,30244495020,122247510,147642116,84249730,505086425,(-1344665864),84249730,2094,73825108]⟩,⟨[fr232,fr1,fr38,fr233,fr23,fr4,fr5,fr39,fr6,fr34,fr7,fr40,fr41],[4,78209460,50234515,787443,107366756,574632308,143324356,2512144,40180219132,20088853992,44426996,200,131741166]⟩,⟨[fr232,fr21,fr3,fr51,fr4,fr6,fr34,fr7,fr59,fr60,fr64,fr61,fr62,fr63],[2,251948428,629578892,17978800,305294954,20090109566,10044426996,22213498,39104730,19552415,58657245,224562201,270244771,72449621]⟩,⟨[fr232,fr1,fr33,fr2,fr3,fr4,fr5,fr6,fr8,fr60,fr64,fr65,fr66,fr12],[6,117314190,253471010,230052957,9449316,698535999,217348863,3766722,66640494,43657085,197611749,213582141,220594858,30133280988]⟩,⟨[fr232,fr1,fr3,fr51,fr5,fr6,fr34,fr7,fr40,fr49,fr67,fr68,fr64,fr69],[6,117314190,2281966794,260978850,396660094,60270328698,30133280988,66640494,519225068,255844168,259612384,859546712,(-259612384),438923615]⟩,⟨[fr232,fr1,fr21,fr2,fr4,fr5,fr6,fr34,fr186,fr7,fr40,fr64,fr70,fr71],[2,39104730,1256072,216128810,280739036,24555918,20655384686,10044426996,188425040,22213498,376850180,(-188425040),397976732,47893703]⟩,⟨[fr232,fr1,fr21,fr3,fr51,fr6,fr34,fr7,fr40,fr67,fr64,fr72,fr234,fr73],[2,39104730,69014150,363995504,40054308,20090109566,10044426996,22213498,305295054,152647477,(-152647477),80197856,22075508,220405555]⟩,⟨[fr232,fr1,fr21,fr2,fr4,fr6,fr34,fr7,fr64,fr66,fr86,fr87,fr42,fr72],[4,78209460,2512144,530481292,610589908,40180219132,20088853992,44426996,45682570,91364940,45682570,520756322,573297424,115478919]⟩,⟨[fr232,fr1,fr33,fr2,fr4,fr6,fr34,fr7,fr64,fr65,fr66,fr86,fr42,fr63],[2,39104730,519500250,265240646,305294954,20090109566,10044426996,22213498,283219446,520756322,566438792,283219446,286648712,72449621]⟩,⟨[fr232,fr1,fr21,fr2,fr4,fr13,fr6,fr7,fr64,fr66,fr86,fr87,fr44,fr72],[4,78209460,2512144,530481292,610589908,20088853992,2511148,44426996,45682570,91364940,45682570,520756322,573297424,115478919]⟩,⟨[fr232,fr1,fr2,fr4,fr13,fr6,fr7,fr49,fr64,fr65,fr66,fr86,fr44,fr63],[2,39104730,784740896,305294954,10044426996,1255574,22213498,519500250,283219446,520756322,566438792,283219446,(-232851538),72449621]⟩,⟨[fr232,fr1,fr21,fr3,fr4,fr5,fr13,fr6,fr40,fr92,fr72,fr93,fr240],[4,78209460,2512144,487665160,345349262,265240646,20088853992,2511148,200,44426996,5699881,229283046,173875506]⟩,⟨[fr232,fr1,fr21,fr2,fr4,fr5,fr13,fr6,fr8,fr64,fr66,fr72,fr94,fr42],[1,19552365,628036,131364749,152019690,627787,5022213498,627787,11106749,11106749,22213448,28712783,128619613,140813208]⟩,⟨[fr232,fr1,fr2,fr4,fr13,fr6,fr31,fr64,fr66,fr96,fr92,fr63,fr97,fr42],[18,351942570,1338116738,2747654586,90399842964,11300166,575562918,986706048,1973411196,524524538,775484400,652046589,1037744428,2055313870]⟩,⟨[fr232,fr1,fr2,fr4,fr13,fr6,fr31,fr49,fr64,fr66,fr96,fr92,fr63,fr98],[12,234628380,1234630137,1831769724,60266561976,7533444,383708612,1027656935,657804032,1315607464,1041512644,516989600,434697726,349277307]⟩,⟨[fr232,fr1,fr2,fr4,fr13,fr6,fr8,fr49,fr64,fr66,fr96,fr92,fr107,fr108],[3,58657095,395976861,457942431,15066640494,1883361,4995941,286020676,148948333,297896516,143952392,28324306,217348863,85420419]⟩,⟨[fr232,fr1,fr21,fr3,fr23,fr4,fr5,fr13,fr6,fr8,fr40,fr64,fr109,fr72],[2,39104730,515734524,490091262,262729498,309529652,258494800,10044426996,1255574,22213498,470051556,(-235025728),257239226,186045179]⟩,⟨[fr232,fr1,fr2,fr4,fr13,fr6,fr31,fr64,fr66,fr92,fr63,fr42,fr97,fr96],[18,351942570,1338116738,2747654586,90399842964,11300166,575562918,986706048,1973411196,775484400,652046589,2055313870,1037744428,524524538]⟩,⟨[fr232,fr1,fr2,fr4,fr13,fr6,fr64,fr65,fr66,fr92,fr63,fr42,fr112,fr113],[2,39104730,265240646,305294954,10044426996,1255574,283219446,520756322,566438792,22213498,72449621,286648712,283219446,519500250]⟩,⟨[fr232,fr1,fr2,fr4,fr13,fr6,fr31,fr64,fr122,fr66,fr63,fr42,fr98,fr32],[54,1055827710,1410568604,8242963758,271199528892,33900498,164419788,(-164419788),1562268966,5920233588,1956139767,8769723220,1030207996,764184234]⟩,⟨[fr232,fr1,fr4,fr13,fr6,fr60,fr64,fr66,fr91,fr92,fr42,fr128,fr129,fr107],[6,117314190,915884862,30133280988,3766722,265240646,574235095,87507306,62212360,66640494,859946136,159274483,420746913,434697726]⟩]
private theorem frk12:FQ.allOk 13 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr232,fr1,fr4,fr13,fr6,fr31,fr49,fr60,fr64,fr66,fr63,fr42,fr32,fr129],[2,39104730,305294954,10044426996,1255574,11058390,29037190,98092612,283219446,174068344,72449621,257611522,33271888,67799350]⟩,⟨[fr232,fr1,fr33,fr2,fr4,fr13,fr6,fr40,fr42,fr32,fr123,fr107,fr140],[1,19552365,45690781,132620323,152647477,5022213498,627787,50,143324356,11106749,46318817,72449621,69160102]⟩,⟨[fr232,fr1,fr4,fr13,fr6,fr8,fr49,fr64,fr122,fr66,fr42,fr107,fr142,fr73],[7,136866555,1068532339,35155494486,4394509,77747243,18747004,77747243,189417853,913165548,984523488,507147347,540715794,355692450]⟩,⟨[fr232,fr1,fr33,fr2,fr4,fr13,fr6,fr8,fr64,fr122,fr66,fr63,fr42,fr143],[10,195523650,770459614,21173490,1526474770,50222134980,6277870,111067490,111067490,261005948,1266158272,362248105,1433243560,254728078]⟩,⟨[fr232,fr33,fr2,fr3,fr4,fr5,fr6,fr34,fr7,fr60,fr64,fr61,fr145,fr146],[6,35335316,163412463,330653928,698535999,217348863,60270328698,30133280988,66640494,39103532,117310596,80301153,(-39107426),(-117314190)]⟩,⟨[fr232,fr33,fr2,fr3,fr4,fr5,fr6,fr34,fr7,fr60,fr64,fr61,fr147,fr148],[6,35335316,163412463,330653928,698535999,217348863,60270328698,30133280988,66640494,39103532,117310596,80301153,(-2696),39104730]⟩,⟨[fr232,fr33,fr2,fr3,fr4,fr5,fr6,fr34,fr7,fr59,fr60,fr64,fr61,fr149],[6,35335316,163412463,330653928,698535999,217348863,60270328698,30133280988,66640494,78206764,39103532,117310596,80301153,39107426]⟩]
private theorem frk13:FQ.allOk 13 frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem planE32spread0x66:EvenRules53 32 ⟨500000450,338353210,-413396877,170975940,117119327,-243099613,-166231801,13307648,44368934,220602186,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 2 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ay d0x0 d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 4 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez erz d0x0 d1x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 4 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez erz d0x0 d1x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 4 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez erz d0x0 d1x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 4 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez erz d0x0 d1x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 4 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez erz d0x0 d1x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 9 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 0 ζ h.q.hc h.q.hi h.q.hr h.bi h.so re un ut yn hg hw d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn hg d0x0 d1x0 d1x2 d1x3
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 3 ζ h.q.hc h.q.hi h.bi h.so un ut uv yn hg ie hw d1x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (10) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 4 ζ h.q.he.2 h.q.hv.1 h.q.ha h.bi un ut yn cm hg lm high.w2 d0x0 d1x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so un ay lm high.eq d0x0 d1x0 d2x0 d3x0
     ·rcases step53 k (21) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·rcases step53 w (38) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 6 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so un ut yn hg la hw high.eq d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi un ut yn hg high.eq d2x0 d6x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (12) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 un ut yn hg la high.eq d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 1 h.q.hv.1 h.b0 h.so ie high.eq d1x0 d3x0 d5x0 d6x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 h.q.hv.1 ie high.eq high.w5 d0x0 d1x0 d3x0 d4x0 d5x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut yn high.eq d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ut yn high.eq d0x0 d1x0 d2x0 d3x0 d5x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d3x1 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·rcases step53 k (19) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 un hg high.eq d3x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ay high.eq d1x0 d2x0 d5x0 d6x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x0 d3x1 d3x2 d4x0 d5x0 d6x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x0 d3x1 d3x2 d4x0 d5x0 d6x1
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 h.q.hv.1 ie high.eq d1x0 d3x1 d3x2 d5x0 d7x0
         ·rcases step53 w (43) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.1 hg high.eq d3x1 d6x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x0 d3x2 d4x0 d7x0 d8x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 h.q.hv.1 ie high.eq d1x0 d3x1 d3x2 d5x0 d7x0
         ·rcases step53 w (43) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.1 hg high.eq d3x1 d6x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x0 d3x2 d4x0 d7x0 d8x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d3x1 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay hg high.eq d3x2 d5x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x0 d3x1 d4x0 d5x0 d6x1 d6x2
        ·rcases step53 a (3) with d7x0|d7x0
         ·rcases step53 p (58) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d2x0 d6x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d7x0 d9x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d2x0 d6x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d7x0 d9x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 ay d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (11) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 0 h.q.he.2 hg lm d2x0 d6x1 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 19 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d5x0 d6x1 d9x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 2 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d5x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 20 ζ h.q.hc h.bi h.pay.pole.1 un lm high.eq d1x0 d2x0 d3x1 d4x0 d6x1 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.hi ay ie high.eq d1x0 d3x2 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 21 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d1x0 d2x0 d5x0 d7x0 d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d5x0 d8x0 d9x0
           ·rcases step53 w (45) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 22 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un hg d2x0 d7x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 23 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d6x2 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 24 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d5x0 d11x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 2 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d5x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 20 ζ h.q.hc h.bi h.pay.pole.1 un lm high.eq d1x0 d2x0 d3x1 d4x0 d6x1 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.hi ay ie high.eq d1x0 d3x2 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 21 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d1x0 d2x0 d5x0 d7x0 d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d5x0 d8x0 d9x0
           ·rcases step53 w (45) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 22 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un hg d2x0 d7x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 23 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d6x2 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 24 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d5x0 d11x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un yn hg high.eq d2x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 26 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq d0x0 d1x0 d2x0 d2x1 d3x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 27 ζ h.q.he.1 h.q.hi h.bi h.so un ut yn ya lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 28 ζ h.q.he.1 h.q.hi h.bi h.so un ut yn ya lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 29 ζ h.q.hi h.q.hv.1 h.bi h.so un ut yn cm lm la high.eq high.w2 d1x1
theorem planE32spread2x66:EvenRules53 32 ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 10 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so yn ay ezr erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 11 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 12 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 ut ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut d0x0 d2x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 16 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 17 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut yn kz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.bi h.so un ut yn hg d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 31 ζ h.q.hc h.q.hv.1 h.b0 h.so un ut ue yn hg d2x0 d3x0 d4x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·rcases step53 k (-1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so re un ut yn hg d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 1 ζ h.q.hc h.q.he.2 h.bi h.so un ut yn hg d1x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 2 h.q.hv.1 h.q.hv.2 hw d2x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut yn hg d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 3 h.q.hv.1 h.q.hv.2 hw d0x0 d4x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases step53 w (3) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so un ut yn hg d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 4 ζ h.q.hc h.q.he.2 h.b0 h.so un ut yn hg hw d1x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut yn hg hw d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so un ut yn hg hw d0x0 d5x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x3 d1x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 d1x3 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.pay.pole.1 yn hg d0x0 d1x0 d1x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 4 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 5 h.q.hv.2 hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d3x0 d4x0 d5x0 d5x3 d5x5
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv yn hg hw d5x0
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
  ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 20 ζ h.q.he.2 h.q.hv.1 h.q.ha h.bi un ut yn cm hg lm high.w2 d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (12) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so un ut yn hg high.eq d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 22 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so un ut ay high.eq d0x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut ay high.eq high.w5 d0x0 d1x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 24 ζ h.q.he.2 h.q.hi h.b0 h.so un ut yn lm la high.eq d0x0 d2x0 d2x1
    ·rcases step53 r (64) with d3x0|d3x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 25 ζ h.q.he.2 h.b0 h.so av yn lm la high.eq d0x0 d2x0 d2x1 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 26 ζ h.q.hv.1 h.b0 h.pay.pole.1 ut yn ie lm la high.w2 d2x0 d2x1 d3x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 1 h.q.he.2 h.q.ha lm high.eq high.w2 d2x0 d4x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 h.q.hi d0x0 d3x0 d4x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 2 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 2 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x0 d4x1
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 27 ζ h.q.he.2 h.q.hi h.bi h.so av ay lm high.eq d0x0 d2x0 d2x1 d3x0 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 28 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so un ut yn la high.eq d2x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 29 ζ h.q.he.2 h.q.hi h.bi un ut yn high.eq d0x0 d2x0 d2x1 d3x0 d4x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d4x1 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (32) with d6x0|d6x0
        ·rcases step53 k (63) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (7) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so high.eq d2x0 d4x1 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.q.hv.1 ie high.eq d2x0 d3x0 d4x2 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 30 ζ h.q.he.2 h.bi h.pay.pole.1 ut high.eq d0x0 d2x0 d2x1 d4x1 d4x2 d5x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 31 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut ay high.eq d0x0 d2x0 d2x1 d4x2 d6x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d4x1 d5x0
       ·rcases step53 k (64) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 4 h.q.he.2 h.q.hv.1 h.b0 h.so high.eq d2x0 d4x1 d4x2 d6x0 d7x0
         ·rcases step53 w (129) with d8x0|d8x0
          ·rcases step53 k (63) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (7) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 5 h.q.he.2 h.q.hv.1 h.b0 h.so high.eq d2x0 d4x2 d7x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d3x0 d8x0 d9x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 0 ζ h.q.he.2 h.bi h.pay.pole.1 ut d0x0 d2x0 d2x1 d3x0 d5x0 d7x0 d8x0 d9x0
          ·rcases step53 r (65) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 3 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (32) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 1 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 ut ay high.eq d2x0 d2x1 d6x0 d10x0
        ·rcases splitGap53 h.q.hp (by decide) (32) with d7x0|d7x0
         ·rcases step53 b (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 2 ζ h.q.he.2 h.pay.pole.1 ut lm high.eq d0x0 d2x0 d2x1 d4x1 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 3 ζ h.q.he.2 h.bi h.pay.pole.1 ut lm high.eq d0x0 d2x0 d2x1 d5x0 d6x0 d7x0 d8x0
         ·rcases step53 w (130) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 4 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d2x0 d2x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 5 ζ h.q.he.2 h.bi h.so h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d2x1 d6x0 d8x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 6 ζ h.q.he.2 h.q.hi h.b0 h.so un ut yn cm lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 yn cm hg high.eq d0x0 d0x1 d0x5 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 9 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (32) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 4 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 10 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn high.eq d0x0 d0x1 d0x5 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 11 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm high.eq high.w2 d0x0 d0x1 d0x5 d2x1
theorem planE32volume0x66:EvenRules53 32 ⟨285267800,132620323,-143324356,72449621,46318817,-117511566,-69160102,11106749,19552365,116883530,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 18 ζ h.q.hc h.q.hv.1 h.bi h.so un yn ay ez erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 19 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 20 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay d0x0 d1x1 d3x0
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 22 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 23 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 22 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 23 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 22 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 23 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 22 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 23 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 22 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 23 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un d0x0 d2x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 25 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 26 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 12 ζ h.q.hc h.q.hr h.q.hs h.b0 h.bi h.so re un ut yn hg hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (10) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 13 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi un ut yn cm lm high.eq high.w2 d0x0 d1x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ay lm high.eq d0x0 d1x0 d2x0
    ·rcases step53 k (21) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases step53 w (38) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 15 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so un ut yn hg ie la hw high.eq d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut av yn hg high.eq d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (12) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 17 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 un ut yn hg la high.eq d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 1 h.q.hv.1 h.b0 h.so ie high.eq d1x0 d2x0 d4x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 h.q.hv.1 ie high.eq high.w5 d0x0 d1x0 d2x0 d3x0 d4x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut yn high.eq d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 19 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ut yn high.eq d0x0 d1x0 d2x0 d4x0 d5x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn high.eq d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 21 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq d0x0 d1x0 d2x0 d4x0 d5x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d2x1 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·rcases step53 r (26) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 4 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d2x1 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 22 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un hg d3x0 d4x0 d5x0 d6x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ay high.eq d1x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d2x1 d6x1
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 24 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d1x0 d2x2 d3x0 d4x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d2x1 d6x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 25 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya ie high.eq d1x0 d2x2 d3x0 d4x0 d5x1
       ·rcases step53 k (26) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 h.q.hv.1 ie high.eq d1x0 d2x1 d2x2 d4x0 d6x0
        ·rcases step53 w (43) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.1 hg high.eq d2x1 d5x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 26 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ie high.eq d1x0 d2x2 d3x0 d6x0 d7x0
       ·rcases step53 k (26) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 h.q.hv.1 ie high.eq d1x0 d2x1 d2x2 d4x0 d6x0
        ·rcases step53 w (43) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.1 hg high.eq d2x1 d5x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 26 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ie high.eq d1x0 d2x2 d3x0 d6x0 d7x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d2x1 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 27 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay hg high.eq d2x2 d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 28 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d1x0 d3x0 d4x0 d5x0 d6x1 d6x2
        ·rcases step53 a (3) with d7x0|d7x0
         ·rcases step53 p (58) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d5x0 d6x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 29 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d3x0 d4x0 d5x0 d7x0 d9x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d5x0 d6x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 29 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d3x0 d4x0 d5x0 d7x0 d9x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 ay d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 30 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d4x0 d5x0 d6x1 d8x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 2 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d4x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 31 ζ h.q.hc h.bi h.pay.pole.1 un lm high.eq d1x0 d2x1 d3x0 d5x0 d6x1 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.hi ay ie high.eq d1x0 d2x2 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 0 ζ h.q.hc h.bi h.pay.pole.1 un ya ie lm high.eq d1x0 d4x0 d5x0 d7x0 d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d4x0 d8x0 d9x0
           ·rcases step53 w (45) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un hg d5x0 d7x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 2 ζ h.q.hc h.bi h.pay.pole.1 un ay ie high.eq high.w5 d1x0 d5x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d4x0 d5x0 d11x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 2 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d4x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 31 ζ h.q.hc h.bi h.pay.pole.1 un lm high.eq d1x0 d2x1 d3x0 d5x0 d6x1 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.hi ay ie high.eq d1x0 d2x2 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 0 ζ h.q.hc h.bi h.pay.pole.1 un ya ie lm high.eq d1x0 d4x0 d5x0 d7x0 d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d4x0 d8x0 d9x0
           ·rcases step53 w (45) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un hg d5x0 d7x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 2 ζ h.q.hc h.bi h.pay.pole.1 un ay ie high.eq high.w5 d1x0 d5x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d4x0 d5x0 d11x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d2x1 d5x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 4 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 5 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 6 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn cm lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
