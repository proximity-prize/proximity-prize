import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17547086 (.sub (.v 0) (.v 1))) (.mul 17848850 (.v 1))) (.mul (-16765892) (.v 2))) (.mul 4423612 (.v 3))) (.mul 9428956 (.sub (.v 4) (.v 5)))) (.mul (-11835856) (.v 6))) (.mul (-3257110) (.sub (.v 7) (.v 5)))) (.mul 945316 (.v 8))) (.mul 252019 (.v 9))) (.mul 1449180 (.v 10))) (.mul 619825 (.v 11))) (.mul 238578 (.v 12))) (.mul 98545 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.mul 0 (.k 32)) (.v 13)
private noncomputable def fr16:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fr17:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr18:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fr19:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def fr20:FQ.R:=.le (.neg (.k 32)) (.v 11)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr22:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr23:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr24:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr25:FQ.R:=.le (.mul (-4) (.k 32)) (.v 12)
private noncomputable def fr26:FQ.R:=.le (.mul (-3) (.k 32)) (.v 13)
private noncomputable def fr27:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr28:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr29:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr30:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr31:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr32:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr33:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr34:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr36:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr37:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr39:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr41:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr42:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr43:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr44:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr45:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr46:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr47:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr48:FQ.R:=.le (.v 9) (.k 62)
private noncomputable def fr49:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr51:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr52:FQ.R:=.le (.v 14) (.k 3)
private noncomputable def fr53:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr54:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 14)
private noncomputable def fr55:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 1))
private noncomputable def fr56:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr57:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fr58:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr59:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr60:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr61:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr62:FQ.R:=.le (.v 14) (.k 2)
private noncomputable def fr63:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fr64:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 14)
private noncomputable def fr65:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr66:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr67:FQ.R:=.le (.v 9) (.k 88)
private noncomputable def fr68:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr69:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr70:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 9)
private noncomputable def fr71:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def fr72:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def fr73:FQ.R:=.le (.v 9) (.k 87)
private noncomputable def fr74:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr75:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr76:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 9)
private noncomputable def fr77:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 4)
private noncomputable def fr78:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def fr79:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr80:FQ.R:=.le (.mul (-8) (.k 32)) (.v 12)
private noncomputable def fr81:FQ.R:=.le (.mul (-6) (.k 32)) (.v 13)
private noncomputable def fr82:FQ.R:=.le (.mul 3 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr83:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr84:FQ.R:=.le (.mul (-12) (.k 32)) (.v 12)
private noncomputable def fr85:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fr86:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr87:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr88:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr89:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def fr90:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr91:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17547086 (.sub (.v 0) (.v 1))) (.mul 17848850 (.v 1))) (.mul (-16765892) (.v 2))) (.mul 4423612 (.v 3))) (.mul 9428956 (.sub (.v 4) (.v 5)))) (.mul (-11835856) (.v 6))) (.mul (-3257110) (.sub (.v 7) (.v 5)))) (.mul 945316 (.v 8))) (.mul 25687974 (.v 6))) (.mul 252019 (.v 9))) (.mul 1449180 (.v 10))) (.mul (-5217718) (.v 11))) (.mul 619825 (.v 12))) (.mul 238578 (.v 13))) (.mul 98545 (.v 14))) (.k 0)
private noncomputable def fr92:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def fr93:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr94:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr95:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr96:FQ.R:=.le (.sub (.v 11) (.k 32)) (.v 8)
private noncomputable def fr97:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def fr98:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr99:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr100:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr101:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr102:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr103:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr104:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def fr105:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr106:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr107:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr108:FQ.R:=.le (.mul (-12) (.k 32)) (.v 13)
private noncomputable def fr109:FQ.R:=.le (.mul 2 (.k 32)) (.v 11)
private noncomputable def fr110:FQ.R:=.eq (.v 11) (.k 32)
private noncomputable def fr111:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr112:FQ.R:=.eq (.v 11) (.mul 3 (.k 32))
private noncomputable def fr113:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr114:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def fr115:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def fr116:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fr117:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr118:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 13)
private noncomputable def fr119:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr120:FQ.R:=.le (.mul 5 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr121:FQ.R:=.le (.mul (-4) (.k 32)) (.v 13)
private noncomputable def fr122:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr123:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr124:FQ.R:=.le (.mul (-5) (.k 32)) (.v 13)
private noncomputable def fr125:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr126:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def fr127:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def fr128:FQ.R:=.le (.mul 2 (.k 32)) (.v 12)
private noncomputable def fr129:FQ.R:=.le (.mul 0 (.k 32)) (.v 14)
private noncomputable def fr130:FQ.R:=.le (.mul 4 (.k 32)) (.v 12)
private noncomputable def fr131:FQ.R:=.le (.mul 6 (.k 32)) (.v 14)
private noncomputable def fr132:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def fr133:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr134:FQ.R:=.le (.mul 2 (.k 32)) (.v 13)
private noncomputable def fr135:FQ.R:=.le (.v 16) (.mul 2 (.k 32))
private noncomputable def fr136:FQ.R:=.le (.v 15) (.mul 2 (.k 32))
private noncomputable def fr137:FQ.R:=.le (.mul 9 (.k 32)) (.v 13)
private noncomputable def fr138:FQ.R:=.le (.v 16) (.mul 3 (.k 32))
private noncomputable def fr139:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 12)
private noncomputable def fr140:FQ.R:=.le (.v 17) (.mul 3 (.k 32))
private noncomputable def fr141:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr142:FQ.R:=.le (.v 15) (.mul 3 (.k 32))
private noncomputable def fr143:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr144:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr145:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 17))) (.v 13)
private noncomputable def fr146:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr147:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 12)
private noncomputable def fr148:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr149:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr150:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 12)
private noncomputable def fr151:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 15))) (.v 14)
private noncomputable def fr152:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 16))) (.v 13)
private noncomputable def fr153:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr154:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 15)) (.v 4))
private noncomputable def fr155:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 32))
private noncomputable def fr156:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 32))
private noncomputable def fr157:FQ.R:=.le (.mul (-9) (.k 32)) (.v 13)
private noncomputable def fr158:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def fr159:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def fr160:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def fr161:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def fr162:FQ.R:=.le (.v 4) (.k 28)
private noncomputable def fr163:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr164:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 14))
private noncomputable def fr165:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 4)
private noncomputable def fr166:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr167:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr168:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr169:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr170:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def fr171:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr172:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def fr173:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr174:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fr175:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr176:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr177:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr179:FQ.R:=.le (.v 7) (.k 42)
private noncomputable def fr180:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def fr181:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def fr182:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fr183:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr184:FQ.R:=.le (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr185:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr186:FQ.R:=.le (.mul (-3) (.k 32)) (.v 14)
private noncomputable def fr187:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr188:FQ.R:=.le (.v 3) (.k 26)
private noncomputable def fr189:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def fr190:FQ.R:=.le (.v 10) (.k 11)
private noncomputable def fr191:FQ.R:=.le (.add (.k 11) (.k 1)) (.v 10)
private noncomputable def fr192:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr193:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr194:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr195:FQ.R:=.le (.v 9) (.k 79)
private noncomputable def fr196:FQ.R:=.le (.add (.k 79) (.k 1)) (.v 9)
private noncomputable def fr197:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr198:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr199:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr200:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr201:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr202:FQ.R:=.le (.mul (-8) (.k 32)) (.v 13)
private noncomputable def fr203:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr204:FQ.R:=.eq (.v 11) (.mul 2 (.k 32))
private noncomputable def fr205:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 32))
private noncomputable def fr206:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 32))
private noncomputable def fr207:FQ.R:=.le (.mul 11 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr208:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 32))
private noncomputable def fr209:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 32))
private noncomputable def fr210:FQ.R:=.le (.mul 17 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr211:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1749103091 (.sub (.v 0) (.v 1))) (.mul 1786704536 (.v 1))) (.mul (-1678353542) (.v 2))) (.mul 434880934 (.v 3))) (.mul 951764641 (.sub (.v 4) (.v 5)))) (.mul 1386645510 (.v 6))) (.mul (-324495875) (.sub (.v 7) (.v 5)))) (.mul 96087264 (.v 8))) (.mul 25227644 (.v 9))) (.mul 145058969 (.v 10))) (.mul 61899026 (.v 11))) (.mul 30823122 (.v 12))) (.k 0)
private noncomputable def fr212:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 13)
private noncomputable def fr213:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr214:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr215:FQ.R:=.le (.v 13) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr216:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul 2 (.v 7)))
private noncomputable def fr217:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr218:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.v 13) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr219:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 13))
private noncomputable def fr220:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr221:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 13)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr222:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 13)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr223:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 13)) (.v 6)) (.v 9)
private noncomputable def fr224:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 13))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr225:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fr226:FQ.R:=.le (.sub (.v 13) (.v 14)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr227:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 14)))
private noncomputable def fr228:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 13)
private noncomputable def fr229:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1749103091 (.sub (.v 0) (.v 1))) (.mul 1786704536 (.v 1))) (.mul (-1678353542) (.v 2))) (.mul 434880934 (.v 3))) (.mul 951764641 (.sub (.v 4) (.v 5)))) (.mul 1386645510 (.v 6))) (.mul (-324495875) (.sub (.v 7) (.v 5)))) (.mul 96087264 (.v 8))) (.mul 10 (.v 6))) (.mul 25227644 (.v 9))) (.mul 145058969 (.v 10))) (.mul (-525004201) (.v 11))) (.mul 61899026 (.v 12))) (.mul 30823122 (.v 13))) (.k 0)
private noncomputable def fr230:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr231:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 17))
private noncomputable def fr232:FQ.R:=.le (.mul 2 (.add (.k 17) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr233:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr234:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def fr235:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fr236:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr237:FQ.R:=.le (.v 14) (.k 32)
private noncomputable def fr238:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fr239:FQ.R:=.le (.sub (.v 14) (.k 32)) (.v 12)
private noncomputable def fr240:FQ.R:=.le (.v 14) (.mul 2 (.k 32))
private noncomputable def fr241:FQ.R:=.le (.v 14) (.mul 3 (.k 32))
private noncomputable def fr242:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 15))) (.v 13)
private noncomputable def fr243:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr244:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 14))) (.v 13)
private noncomputable def fr245:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 14)) (.v 4))
private noncomputable def fr246:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fr247:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def fr248:FQ.R:=.le (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr249:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)))) (.mul 2 (.v 9))
private noncomputable def fr250:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def fr251:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr252:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr253:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fr254:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr255:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1777330381 (.sub (.v 0) (.v 1))) (.mul 1777330381 (.v 1))) (.mul (-1669426983) (.v 2))) (.mul 468958113 (.v 3))) (.mul 910373409 (.sub (.v 4) (.v 5)))) (.mul (-1379324503) (.v 6))) (.mul (-346223573) (.sub (.v 7) (.v 5)))) (.mul 70055065 (.v 8))) (.mul 25094585 (.v 9))) (.mul 136446642 (.v 10))) (.mul 10000 (.v 11))) (.mul 41794282 (.v 12))) (.mul 13223695 (.v 13))) (.mul 30781130 (.v 14))) (.k 0)
private noncomputable def fr256:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr257:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr258:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr259:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr260:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr261:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr262:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr263:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr264:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr265:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr266:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr267:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr268:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr269:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr270:FQ.R:=.le (.v 15) (.k 2)
private noncomputable def fr271:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr272:FQ.R:=.le (.add (.k 62) (.k 1)) (.v 9)
private noncomputable def fr273:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 15)
private noncomputable def fr274:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr275:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1777330381 (.sub (.v 0) (.v 1))) (.mul 1777330381 (.v 1))) (.mul (-1669426983) (.v 2))) (.mul 468958113 (.v 3))) (.mul 910373409 (.sub (.v 4) (.v 5)))) (.mul (-1379324503) (.v 6))) (.mul (-346223573) (.sub (.v 7) (.v 5)))) (.mul 70055065 (.v 8))) (.mul 1539643146 (.v 6))) (.mul 25094585 (.v 9))) (.mul 136446642 (.v 10))) (.mul (-470869166) (.v 11))) (.mul 10000 (.v 12))) (.mul 41794282 (.v 13))) (.mul 13223695 (.v 14))) (.mul 30781130 (.v 15))) (.k 0)
private noncomputable def fr276:FQ.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def fr277:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr278:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr279:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def fr280:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr281:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr282:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr283:FQ.R:=.le (.mul (-12) (.k 32)) (.v 14)
private noncomputable def fr284:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 14)
private noncomputable def fr285:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr286:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr287:FQ.R:=.le (.mul (-5) (.k 32)) (.v 14)
private noncomputable def fr288:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr289:FQ.R:=.le (.v 17) (.k 32)
private noncomputable def fr290:FQ.R:=.le (.mul (-4) (.k 32)) (.v 15)
private noncomputable def fr291:FQ.R:=.le (.mul 0 (.k 32)) (.v 15)
private noncomputable def fr292:FQ.R:=.le (.mul 4 (.k 32)) (.v 13)
private noncomputable def fr293:FQ.R:=.le (.mul 6 (.k 32)) (.v 15)
private noncomputable def fr294:FQ.R:=.le (.mul 2 (.k 32)) (.v 14)
private noncomputable def fr295:FQ.R:=.le (.v 17) (.mul 2 (.k 32))
private noncomputable def fr296:FQ.R:=.le (.mul 9 (.k 32)) (.v 14)
private noncomputable def fr297:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 13)
private noncomputable def fr298:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr299:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr300:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr301:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr302:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr303:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr304:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 13)
private noncomputable def fr305:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr306:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr307:FQ.R:=.le (.mul (-9) (.k 32)) (.v 14)
private noncomputable def fr308:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr309:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr310:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def fr311:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr312:FQ.R:=.le (.mul (-3) (.k 32)) (.v 15)
private noncomputable def fr313:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr314:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr315:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def fr316:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr317:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def fr318:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr319:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr320:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr321:FQ.R:=.le (.v 9) (.k 53)
private noncomputable def fr322:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def fr323:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr324:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr325:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr326:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr327:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr328:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr329:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr330:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr331:FQ.R:=.le (.mul (-8) (.k 32)) (.v 14)
private noncomputable def fr332:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def frc0:List FQ.C:=[⟨[fr211,fr1,fr35,fr2,fr22,fr3,fr4,fr5,fr143,fr8,fr10,fr11,fr12,fr13],[1,96087264,1466445472,755891861,313634383,37601445,25227644,145058969,233834421,79799962,759376809,324495875,61899026,30823122]⟩,⟨[fr211,fr1,fr20,fr35,fr2,fr3,fr4,fr31,fr46,fr86,fr10,fr87,fr85,fr88],[12,1153047168,742788312,16639746120,4349490192,451217340,302731728,1740707628,3335606320,710203616,8402318092,7527225192,1745661531,369877464]⟩]
private theorem frk0:FQ.allOk 13 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,945316,4396742,301764,252019,1449180,702224,5469622,702224,5664010,2016712,(-2406900),619825,238578,98545]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr15],[1,945316,4396742,301764,252019,1449180,702224,5469622,702224,5664010,2016712,(-2406900),619825,238578,98545]⟩,⟨[fr0,fr11,fr16],[0,4,(-1)]⟩,⟨[fr0,fr11,fr16],[0,4,(-1)]⟩,⟨[fr0,fr11,fr17],[0,4,1]⟩,⟨[fr0,fr11,fr18],[0,(-4),1]⟩,⟨[fr0,fr11,fr18],[0,(-4),1]⟩,⟨[fr0,fr11,fr19],[0,(-4),1]⟩,⟨[fr0,fr16,fr11],[0,(-1),4]⟩,⟨[fr0,fr16,fr11],[0,(-1),4]⟩,⟨[fr0,fr1,fr20,fr2,fr3,fr37,fr31,fr32,fr9,fr16,fr25,fr26,fr33,fr66,fr70],[1,945316,619825,11270812,301764,6171846,3085923,1404448,7680722,(-1105903),238578,98545,1636743,3421160,252019]⟩,⟨[fr0,fr1,fr20,fr74,fr2,fr3,fr31,fr32,fr9,fr16,fr25,fr26,fr33,fr76,fr77],[1,945316,619825,2750686,11270812,301764,3085923,1404448,7680722,(-1105903),238578,98545,1636743,252019,6171846]⟩,⟨[fr0,fr16,fr17],[0,1,1]⟩,⟨[fr0,fr16,fr18],[0,(-1),1]⟩,⟨[fr0,fr16,fr18],[0,(-1),1]⟩,⟨[fr0,fr16,fr19],[0,(-1),1]⟩,⟨[fr0,fr78,fr11],[0,(-1),4]⟩,⟨[fr0,fr78,fr11],[0,(-1),4]⟩,⟨[fr0,fr78,fr16],[0,(-1),1]⟩,⟨[fr0,fr78,fr16],[0,(-1),1]⟩,⟨[fr0,fr78,fr18],[0,(-1),1]⟩,⟨[fr0,fr78,fr18],[0,(-1),1]⟩,⟨[fr0,fr78,fr19],[0,(-1),1]⟩,⟨[fr0,fr82,fr11],[0,1,4]⟩,⟨[fr0,fr82,fr11],[0,1,4]⟩,⟨[fr0,fr82,fr16],[0,1,1]⟩,⟨[fr0,fr82,fr16],[0,1,1]⟩,⟨[fr0,fr82,fr18],[0,1,1]⟩,⟨[fr0,fr82,fr18],[0,1,1]⟩,⟨[fr0,fr82,fr19],[0,1,1]⟩,⟨[fr0,fr85,fr11],[0,1,(-4)]⟩,⟨[fr0,fr85,fr11],[0,1,(-4)]⟩,⟨[fr0,fr85,fr16],[0,1,(-1)]⟩,⟨[fr0,fr85,fr16],[0,1,(-1)]⟩,⟨[fr0,fr85,fr17],[0,1,1]⟩,⟨[fr0,fr1,fr20,fr74,fr2,fr3,fr4,fr31,fr86,fr32,fr10,fr87,fr85,fr88,fr89],[1,945316,619825,3884436,11645938,301764,252019,1449180,3273486,7951420,4407236,6171846,1641505,238578,98545]⟩]
private theorem frk1:FQ.allOk 14 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr0,fr1,fr20,fr74,fr2,fr3,fr4,fr31,fr86,fr32,fr10,fr87,fr85,fr88,fr15],[1,945316,619825,3884436,11645938,301764,252019,1449180,3273486,7951420,4407236,6171846,1641505,238578,98545]⟩,⟨[fr0,fr1,fr20,fr74,fr2,fr3,fr4,fr31,fr86,fr32,fr10,fr87,fr88,fr19,fr90],[1,945316,619825,3884436,11645938,301764,252019,1449180,3273486,7951420,4407236,6171846,238578,1542960,98545]⟩,⟨[fr211,fr1,fr20,fr35,fr21,fr22,fr3,fr4,fr212,fr8,fr9,fr16,fr25,fr213,fr214],[1548,148743084672,95819692248,4672055123259,2372366038000,346385315199,58207036860,26577321578,80598426542,302233028401,2142696418836,(-329495774542),47714192856,18223069872,12475071334]⟩,⟨[fr211,fr1,fr20,fr35,fr21,fr29,fr3,fr215,fr4,fr31,fr16,fr25,fr213,fr33,fr216],[4,384349056,247596104,6801119572,42018257048,48731671216,150405780,16837420088,100910576,1254537532,(-7466945403),123292488,1254537532,674301656,18091957620]⟩,⟨[fr211,fr1,fr20,fr35,fr21,fr22,fr3,fr215,fr31,fr9,fr16,fr25,fr213,fr33,fr217],[42,4035665088,2599759092,125628575732,48231601944,4991005016,1579260690,5216274142,13172644086,64659030594,(-10027117243),1294571124,81531098,7080167388,529780524]⟩,⟨[fr211,fr1,fr20,fr35,fr22,fr3,fr215,fr5,fr31,fr8,fr9,fr16,fr25,fr213,fr218],[42,4035665088,2599759092,96467245960,15736154668,1579260690,15559608182,2861351040,3231125658,9941518428,25303905954,(-10531670123),1294571124,333807538,529780524]⟩,⟨[fr211,fr1,fr20,fr35,fr21,fr22,fr3,fr31,fr9,fr16,fr25,fr213,fr33,fr219,fr220],[42,4035665088,2599759092,109653628914,26877318788,7599142087,1579260690,13172644086,48684083776,(-10027117243),1294571124,81531098,7080167388,7987473409,529780524]⟩,⟨[fr211,fr1,fr20,fr35,fr29,fr3,fr215,fr5,fr6,fr8,fr9,fr16,fr25,fr213,fr221],[62,5957410368,3837739612,125730150500,34624117944,2331289590,61433613890,8993656078,3084612012,20987637752,13729263078,(-16823110577),1911033564,1130943230,782056964]⟩,⟨[fr211,fr1,fr20,fr35,fr29,fr3,fr215,fr5,fr6,fr8,fr9,fr16,fr25,fr213,fr222],[62,5957410368,3837739612,134433687680,15955661384,2331289590,54243735350,8993656078,5607376412,22249019952,21802109158,(-15561728377),1911033564,500252130,782056964]⟩,⟨[fr211,fr1,fr20,fr35,fr21,fr22,fr3,fr4,fr223,fr212,fr8,fr9,fr16,fr25,fr214],[1548,148743084672,95819692248,4672055123259,2372366038000,346385315199,58207036860,8354251706,18223069872,80598426542,302233028401,2142696418836,(-329495774542),47714192856,12475071334]⟩,⟨[fr211,fr1,fr20,fr35,fr21,fr29,fr22,fr3,fr212,fr8,fr9,fr16,fr25,fr224,fr214],[54,5188712256,3342547404,168802391003,116533588749,19948304511,2083481517,2030478030,6811463880,4543176327,85659279486,(-13313047909),1664448588,309038623,435176907]⟩,⟨[fr211,fr1,fr20,fr35,fr29,fr3,fr215,fr5,fr6,fr46,fr8,fr16,fr25,fr224,fr216],[12,1153047168,742788312,21644206912,2048944104,451217340,13653497628,1740707628,10564073208,9091482576,4499907912,(-6105537629),369877464,100910576,15167156268]⟩,⟨[fr211,fr1,fr20,fr35,fr2,fr21,fr22,fr3,fr215,fr31,fr9,fr16,fr25,fr33,fr217],[2,192174528,123798052,5931841498,163062196,2203564552,245431772,75202890,252276440,627268766,3032412258,(-469716907),61646244,337150828,25227644]⟩,⟨[fr211,fr1,fr20,fr35,fr2,fr22,fr3,fr215,fr5,fr6,fr8,fr9,fr16,fr25,fr218],[2,192174528,123798052,4577782782,667615076,590384728,75202890,756829320,290117938,73768076,664152804,1014200738,(-469716907),61646244,25227644]⟩,⟨[fr211,fr1,fr20,fr35,fr21,fr22,fr14,fr3,fr31,fr9,fr16,fr25,fr33,fr219,fr220],[2,192174528,123798052,5338074374,1520583184,126976698,163062196,75202890,627268766,2438645134,(-469716907),61646244,337150828,296883562,25227644]⟩,⟨[fr211,fr1,fr20,fr35,fr2,fr22,fr3,fr215,fr31,fr9,fr16,fr25,fr33,fr221,fr49],[2,192174528,123798052,2904524218,415338636,749984652,75202890,2018211520,627268766,5094978,(-469716907),61646244,337150828,25227644,3346517128]⟩,⟨[fr211,fr1,fr20,fr35,fr2,fr3,fr5,fr16,fr25,fr221,fr58,fr225,fr167,fr60,fr68],[2,192174528,123798052,2899429240,2438645134,75202890,290117938,(-469716907),61646244,25227644,3356707084,2018211520,1254537532,4791502670,5094978]⟩,⟨[fr211,fr1,fr20,fr35,fr21,fr29,fr3,fr4,fr79,fr31,fr9,fr228,fr78,fr80,fr213],[2,192174528,123798052,11192001064,37219279846,24993104374,75202890,50455288,674301656,290117938,7791441278,627268766,(-1471977999),61646244,627268766]⟩,⟨[fr211,fr1,fr20,fr35,fr21,fr29,fr22,fr14,fr3,fr223,fr8,fr9,fr78,fr80,fr214],[18,1729570752,1114182468,56994860875,35968578551,4177125853,2233379867,1034333468,676826010,309038623,4920124049,26080784178,(-4025631139),554816196,145058969]⟩,⟨[fr211,fr1,fr20,fr35,fr21,fr29,fr3,fr5,fr31,fr212,fr8,fr9,fr78,fr80,fr224],[6,576523584,371394156,16892022950,9107756340,1781301372,225608670,860086812,10267002,756829320,736295316,7583578134,(-1156874281),184938732,50455288]⟩,⟨[fr211,fr1,fr20,fr35,fr29,fr3,fr223,fr79,fr83,fr8,fr9,fr228,fr24,fr82,fr84],[24,2306094336,1485576624,46211736706,14756569174,902434680,170286549,4774479720,145058969,6010339146,6751618771,170286549,21879828275,4400448392,739754928]⟩,⟨[fr229,fr92,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr96,fr97,fr98,fr16,fr108,fr100],[1,61899026,1057945218,438032215,290727048,253125603,25227644,145058969,337150828,96087264,1331871801,328700302,17842568,30823122,880394369]⟩,⟨[fr229,fr92,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr96,fr98,fr117,fr16,fr108,fr109],[1,61899026,1057945218,1318426584,290727048,253125603,25227644,145058969,337150828,96087264,328700302,880394369,17842568,30823122,451477432]⟩,⟨[fr229,fr17,fr116],[0,1,1]⟩,⟨[fr229,fr35,fr2,fr3,fr4,fr79,fr31,fr96,fr97,fr98,fr233,fr117,fr17,fr118,fr13],[8,5260103914,15269624120,1819565178,201821152,2697206624,1160471752,768698112,3105568250,7351813864,1518753618,6536903746,850139987,246584976,495192208]⟩,⟨[fr229,fr1,fr35,fr2,fr3,fr102,fr4,fr5,fr6,fr143,fr98,fr123,fr110,fr137,fr130],[1,96087264,720794390,775183043,255041912,217440467,25227644,145058969,1133519972,880394369,665851130,35685136,525004201,30823122,61899026]⟩,⟨[fr229,fr1,fr35,fr2,fr3,fr102,fr4,fr5,fr6,fr143,fr98,fr123,fr110,fr130,fr137],[1,96087264,720794390,775183043,255041912,217440467,25227644,145058969,1133519972,880394369,665851130,35685136,525004201,61899026,30823122]⟩,⟨[fr229,fr1,fr92,fr35,fr2,fr3,fr102,fr4,fr5,fr98,fr110,fr158,fr81,fr166,fr167],[1,96087264,61899026,1601188759,1655577412,290727048,253125603,25227644,145058969,665851130,525004201,17842568,30823122,880394369,627268766]⟩,⟨[fr229,fr1,fr92,fr2,fr3,fr102,fr4,fr5,fr110,fr160,fr15,fr174,fr167,fr175,fr49],[1,96087264,61899026,989726282,290727048,253125603,25227644,145058969,525004201,17842568,30823122,2267039889,627268766,1386645520,665851130]⟩,⟨[fr229,fr1,fr92,fr35,fr2,fr3,fr4,fr5,fr98,fr110,fr160,fr15,fr167,fr178,fr179],[2,192174528,123798052,2189875106,6854913266,75202890,50455288,290117938,3356707084,1050008402,(-217440467),61646244,1254537532,2773291150,1518753618]⟩,⟨[fr229,fr1,fr92,fr21,fr3,fr102,fr4,fr5,fr98,fr110,fr160,fr15,fr167,fr178,fr180],[8,768698112,495192208,77944833492,15352881068,15052069508,201821152,1160471752,31163383796,4200033608,(-3114025627),246584976,5018150128,20070219636,39081194052]⟩,⟨[fr229,fr1,fr92,fr2,fr3,fr102,fr4,fr5,fr98,fr110,fr160,fr15,fr167,fr181,fr182],[4,384349056,247596104,11667870378,442113802,291708022,100910576,580235876,5546582080,2100016804,951764641,123292488,2509075064,2800783086,4963166256]⟩,⟨[fr229,fr168,fr33],[0,1,1]⟩]
private theorem frk2:FQ.allOk 14 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr0,fr1,fr20,fr21,fr22,fr3,fr4,fr23,fr8,fr9,fr24,fr16,fr25,fr26,fr27,fr28],[43,40648588,26652475,274604846,94140804,12975852,7374887,22345414,81866918,404729476,193686538,(-92244657),10258854,4237435,5035764,3461930]⟩,⟨[fr0,fr1,fr20,fr21,fr29,fr3,fr30,fr4,fr31,fr32,fr16,fr25,fr26,fr27,fr33,fr34],[2,1890632,1239650,205953020,221984938,603528,83251750,504038,6171846,17499866,(-36911397),477156,197090,6171846,3273486,89423596]⟩,⟨[fr0,fr1,fr20,fr35,fr21,fr22,fr3,fr30,fr31,fr9,fr16,fr25,fr26,fr27,fr33,fr36],[14,13234424,8677550,59936049,163100468,15311404,4224696,17376770,43202922,216552808,(-33653092),3340092,1379630,264560,22914402,1764133]⟩,⟨[fr0,fr1,fr20,fr22,fr3,fr30,fr5,fr37,fr31,fr8,fr9,fr16,fr25,fr26,fr27,fr38],[6,5671896,3718950,5966927,1810584,22208300,3833106,16463765,4861974,13653564,36644112,(-15142808),1431468,591270,473410,756057]⟩,⟨[fr0,fr1,fr20,fr35,fr21,fr22,fr3,fr31,fr9,fr16,fr25,fr26,fr27,fr33,fr39,fr40],[14,13234424,8677550,6747499,92006028,23999789,4224696,43202922,163364258,(-33653092),3340092,1379630,264560,22914402,26594275,1764133]⟩,⟨[fr0,fr1,fr20,fr29,fr3,fr30,fr5,fr6,fr32,fr8,fr9,fr16,fr25,fr26,fr27,fr41],[62,58609592,38429150,9388622,18709368,613731069,89849160,25046688,336871470,203850570,142762036,(-169243978),14791836,6109790,11276051,7812589]⟩,⟨[fr0,fr1,fr20,fr3,fr30,fr5,fr37,fr31,fr32,fr8,fr9,fr16,fr25,fr26,fr27,fr42],[2,1890632,1239650,603528,17425953,1897961,1701111,1000399,7458474,5171447,7865208,(-5162750),477156,197090,215377,252019]⟩,⟨[fr0,fr1,fr20,fr21,fr22,fr3,fr4,fr43,fr23,fr8,fr9,fr24,fr16,fr25,fr26,fr28],[43,40648588,26652475,274604846,94140804,12975852,2339123,5035764,22345414,81866918,404729476,193686538,(-92244657),10258854,4237435,3461930]⟩,⟨[fr0,fr1,fr20,fr21,fr29,fr22,fr3,fr8,fr9,fr44,fr24,fr16,fr25,fr26,fr45,fr28],[3,2835948,1859475,27720655,11133585,2904849,905292,8050119,25392254,3780285,14871682,(-7448099),715734,295635,171509,241530]⟩,⟨[fr0,fr1,fr20,fr2,fr3,fr30,fr5,fr6,fr46,fr32,fr8,fr16,fr25,fr26,fr45,fr34],[6,5671896,3718950,36225950,1810584,68766042,8695080,16979266,10190470,46585010,21909936,(-30757451),1431468,591270,504038,76326612]⟩,⟨[fr0,fr1,fr20,fr35,fr2,fr21,fr22,fr3,fr30,fr31,fr9,fr16,fr25,fr26,fr33,fr36],[2,1890632,1239650,8070967,1587360,22393004,2262932,603528,2520190,6171846,30482584,(-4731996),477156,197090,3273486,252019]⟩,⟨[fr0,fr1,fr20,fr2,fr21,fr22,fr3,fr30,fr5,fr6,fr8,fr9,fr16,fr25,fr26,fr38],[2,1890632,1239650,6627740,11291450,253139,603528,7560570,2898360,11837414,12090553,10321064,(-4731996),477156,197090,252019]⟩,⟨[fr0,fr1,fr20,fr35,fr21,fr22,fr47,fr3,fr31,fr9,fr16,fr25,fr26,fr33,fr39,fr40],[2,1890632,1239650,2097757,15486964,1141987,1587360,603528,6171846,24509374,(-4731996),477156,197090,3273486,2986605,252019]⟩,⟨[fr0,fr1,fr20,fr3,fr30,fr37,fr31,fr16,fr25,fr26,fr45,fr33,fr41,fr48,fr49,fr50],[3000,2835948000,1859475000,905292000,32604265485,33297944810,9257769000,(-7736955380),715734000,295635000,28944269,4910229000,412980369,156736545,50297676000,23910342260]⟩,⟨[fr0,fr1,fr20,fr3,fr31,fr32,fr16,fr25,fr26,fr45,fr33,fr41,fr48,fr49,fr51,fr52],[4350,4112124600,2696238750,1312673400,13423765050,41691798945,(-24399027360),1037814300,428670750,700991293,7119832050,1257843638,3522378505,31239831255,160886161840,90112621645]⟩,⟨[fr0,fr35,fr29,fr16,fr45,fr41,fr48,fr58,fr59,fr60],[0,10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[fr0,fr1,fr20,fr2,fr3,fr30,fr31,fr9,fr16,fr25,fr26,fr33,fr41,fr64,fr65,fr49],[2,1890632,1239650,455894,603528,23813176,6171846,240304,(-4731996),477156,197090,3273486,252019,3651656,22171313,33051176]⟩,⟨[fr0,fr64,fr59],[0,1,1]⟩,⟨[fr0,fr21,fr32,fr16,fr45,fr64,fr66,fr67,fr68],[0,93,93,(-10),1,15,98,3,60]⟩,⟨[fr0,fr1,fr20,fr21,fr3,fr31,fr32,fr9,fr16,fr25,fr26,fr45,fr33,fr41,fr66,fr69],[54,51047064,33470550,979427550,16295256,166639842,267739254,808523232,(-107602372),12883212,5321430,4032304,88384122,756057,461068067,197189424]⟩,⟨[fr0,fr1,fr20,fr3,fr30,fr5,fr37,fr31,fr32,fr8,fr9,fr16,fr25,fr26,fr42,fr71],[16,15125056,9917200,4828224,141130640,3553330,28685278,19633550,32961044,29741218,87905396,(-49270949),3817248,1576720,2016152,45659924]⟩,⟨[fr0,fr1,fr20,fr3,fr37,fr31,fr16,fr25,fr26,fr45,fr33,fr42,fr72,fr73,fr49,fr62],[5574,5269191384,3454904550,1682032536,59078381364,17200934802,(-3484963835),1329833772,549289830,782198932,9123205482,596737064,65874797788,2135317018,93453082008,30038610500]⟩,⟨[fr0,fr1,fr20,fr74,fr2,fr3,fr31,fr16,fr25,fr26,fr45,fr33,fr72,fr73,fr49,fr64],[10,9453160,6198250,113215355,79807247,3017640,30859230,13285980,2385780,985450,1028641,16367430,138525680,565733,167658920,15429615]⟩,⟨[fr0,fr35,fr29,fr16,fr45,fr42,fr73,fr58,fr59,fr60],[0,25,312,(-50),2,3,12,(-312),180,240]⟩,⟨[fr0,fr1,fr20,fr2,fr3,fr5,fr6,fr7,fr8,fr16,fr25,fr26,fr45,fr42,fr72,fr62],[194,183391304,120246050,1567507338,58542216,281140920,2623054604,567809680,1626291524,(-48506055),46284132,19117730,8069742,12341230,1480595388,742839970]⟩,⟨[fr0,fr1,fr20,fr3,fr5,fr6,fr32,fr8,fr16,fr25,fr26,fr45,fr72,fr64,fr67,fr75],[206,194735096,127683950,62163384,298531080,1248832676,933540800,1260116476,412270225,49147068,20300270,48905812,4516577452,733587180,94801522,2923064920]⟩,⟨[fr0,fr1,fr20,fr74,fr2,fr3,fr30,fr31,fr8,fr9,fr16,fr25,fr26,fr33,fr64,fr70],[1,945316,619825,3452910,7131553,301764,2734811,2383699,702224,7680722,(-1105903),238578,98545,934519,2734811,252019]⟩,⟨[fr0,fr1,fr20,fr21,fr22,fr3,fr4,fr23,fr8,fr9,fr24,fr16,fr25,fr15,fr27,fr28],[43,40648588,26652475,274604846,94140804,12975852,7374887,22345414,81866918,404729476,193686538,(-92244657),10258854,4237435,5035764,3461930]⟩,⟨[fr0,fr1,fr20,fr21,fr29,fr3,fr30,fr4,fr31,fr32,fr16,fr25,fr15,fr27,fr33,fr34],[2,1890632,1239650,205953020,221984938,603528,83251750,504038,6171846,17499866,(-36911397),477156,197090,6171846,3273486,89423596]⟩,⟨[fr0,fr1,fr20,fr35,fr21,fr22,fr3,fr30,fr31,fr9,fr16,fr25,fr15,fr27,fr33,fr36],[14,13234424,8677550,59936049,163100468,15311404,4224696,17376770,43202922,216552808,(-33653092),3340092,1379630,264560,22914402,1764133]⟩,⟨[fr0,fr1,fr20,fr22,fr3,fr30,fr5,fr37,fr31,fr8,fr9,fr16,fr25,fr15,fr27,fr38],[6,5671896,3718950,5966927,1810584,22208300,3833106,16463765,4861974,13653564,36644112,(-15142808),1431468,591270,473410,756057]⟩,⟨[fr0,fr1,fr20,fr35,fr21,fr22,fr3,fr31,fr9,fr16,fr25,fr15,fr27,fr33,fr39,fr40],[14,13234424,8677550,6747499,92006028,23999789,4224696,43202922,163364258,(-33653092),3340092,1379630,264560,22914402,26594275,1764133]⟩,⟨[fr0,fr1,fr20,fr29,fr3,fr30,fr5,fr6,fr32,fr8,fr9,fr16,fr25,fr15,fr27,fr41],[62,58609592,38429150,9388622,18709368,613731069,89849160,25046688,336871470,203850570,142762036,(-169243978),14791836,6109790,11276051,7812589]⟩,⟨[fr0,fr1,fr20,fr3,fr30,fr5,fr37,fr31,fr32,fr8,fr9,fr16,fr25,fr15,fr27,fr42],[2,1890632,1239650,603528,17425953,1897961,1701111,1000399,7458474,5171447,7865208,(-5162750),477156,197090,215377,252019]⟩,⟨[fr0,fr1,fr20,fr21,fr22,fr3,fr4,fr43,fr23,fr8,fr9,fr24,fr16,fr25,fr15,fr28],[43,40648588,26652475,274604846,94140804,12975852,2339123,5035764,22345414,81866918,404729476,193686538,(-92244657),10258854,4237435,3461930]⟩,⟨[fr0,fr1,fr20,fr21,fr29,fr22,fr3,fr5,fr8,fr9,fr44,fr24,fr16,fr25,fr15,fr45],[3,2835948,1859475,27157085,8959815,1697199,905292,4347540,9257769,24989704,3780285,5613032,(-5837899),715734,295635,252019]⟩]
private theorem frk3:FQ.allOk 15 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr0,fr1,fr20,fr35,fr21,fr3,fr4,fr79,fr31,fr32,fr44,fr24,fr78,fr80,fr81,fr27],[1,945316,619825,114078392,106062433,301764,252019,3273486,1449180,122828325,3085923,38539952,(-7277749),238578,98545,3085923]⟩,⟨[fr0,fr1,fr20,fr21,fr22,fr3,fr43,fr23,fr32,fr8,fr9,fr24,fr78,fr80,fr81,fr28],[2,1890632,1239650,7985276,4106651,603528,343018,1148118,4678246,3644569,14200779,14938081,(-4508042),477156,197090,161020]⟩,⟨[fr0,fr1,fr20,fr21,fr3,fr5,fr31,fr23,fr32,fr8,fr9,fr24,fr78,fr80,fr81,fr45],[6,5671896,3718950,26035480,1810584,8309193,385887,7560570,17919630,6788796,43786520,32540092,(-11675798),1431468,591270,504038]⟩,⟨[fr0,fr1,fr20,fr35,fr21,fr3,fr43,fr79,fr83,fr32,fr8,fr9,fr44,fr82,fr84,fr81],[2,1890632,1239650,17635807,36473072,603528,141743,4164260,120765,12326696,4814306,24024774,141743,3702942,477156,197090]⟩,⟨[fr91,fr92,fr35,fr2,fr3,fr102,fr4,fr79,fr31,fr96,fr97,fr98,fr99,fr100,fr103,fr104],[3,1859475,21981566,22977620,8586014,7680722,756057,9820458,4347540,2835948,39575314,19574788,715734,26196260,1624550,295635]⟩,⟨[fr91,fr105,fr78],[0,1,(-1)]⟩,⟨[fr91,fr105,fr82],[0,1,1]⟩,⟨[fr91,fr105,fr78],[0,1,(-1)]⟩,⟨[fr91,fr105,fr82],[0,1,1]⟩,⟨[fr91,fr16,fr105],[0,(-1),1]⟩,⟨[fr91,fr92,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr96,fr97,fr98,fr16,fr108,fr104,fr100],[3,1859475,31802024,13157162,8586014,7680722,756057,4347540,9820458,2835948,39575314,9754330,522652,715734,295635,26196260]⟩,⟨[fr91,fr16,fr78],[0,1,(-1)]⟩,⟨[fr91,fr16,fr82],[0,1,1]⟩,⟨[fr91,fr109,fr110],[0,1,1]⟩,⟨[fr91,fr16,fr105],[0,(-1),1]⟩,⟨[fr91,fr92,fr35,fr2,fr3,fr102,fr4,fr79,fr31,fr98,fr16,fr108,fr109,fr100,fr111,fr104],[3,1859475,21981566,22977620,8586014,7680722,756057,9820458,4347540,19574788,522652,715734,39575314,26196260,(-2835948),295635]⟩,⟨[fr91,fr16,fr78],[0,1,(-1)]⟩,⟨[fr91,fr16,fr82],[0,1,1]⟩,⟨[fr91,fr16,fr105],[0,(-1),1]⟩,⟨[fr91,fr92,fr35,fr2,fr3,fr102,fr4,fr79,fr31,fr98,fr16,fr108,fr100,fr112,fr113,fr104],[3,1859475,21981566,22977620,8586014,7680722,756057,9820458,4347540,19574788,522652,715734,26196260,(-38629998),945316,295635]⟩,⟨[fr91,fr16,fr78],[0,1,(-1)]⟩,⟨[fr91,fr16,fr82],[0,1,1]⟩,⟨[fr91,fr16,fr105],[0,(-1),1]⟩,⟨[fr91,fr92,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr98,fr16,fr108,fr100,fr114,fr115,fr104],[3,1859475,31802024,13157162,8586014,7680722,756057,4347540,9820458,9754330,522652,715734,26196260,36739366,2835948,295635]⟩,⟨[fr91,fr16,fr78],[0,1,(-1)]⟩,⟨[fr91,fr16,fr82],[0,1,1]⟩,⟨[fr91,fr109,fr110],[0,1,1]⟩,⟨[fr91,fr16,fr105],[0,(-1),1]⟩,⟨[fr91,fr16,fr78],[0,1,(-1)]⟩,⟨[fr91,fr16,fr82],[0,1,1]⟩,⟨[fr91,fr16,fr105],[0,(-1),1]⟩,⟨[fr91,fr16,fr78],[0,1,(-1)]⟩,⟨[fr91,fr16,fr82],[0,1,1]⟩,⟨[fr91,fr16,fr105],[0,(-1),1]⟩,⟨[fr91,fr16,fr78],[0,1,(-1)]⟩,⟨[fr91,fr16,fr82],[0,1,1]⟩]
private theorem frk4:FQ.allOk 15 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr91,fr17,fr105],[0,1,1]⟩,⟨[fr91,fr17,fr116],[0,1,1]⟩,⟨[fr91,fr35,fr2,fr3,fr102,fr4,fr79,fr31,fr96,fr97,fr98,fr117,fr17,fr118,fr13,fr104],[3,21981566,49173880,8586014,7680722,756057,9820458,4347540,2835948,13379054,19574788,26196260,1624550,715734,1859475,295635]⟩,⟨[fr91,fr120,fr105],[0,1,1]⟩,⟨[fr91,fr120,fr116],[0,1,1]⟩,⟨[fr91,fr120,fr78],[0,1,1]⟩,⟨[fr91,fr122,fr105],[0,1,1]⟩,⟨[fr91,fr122,fr116],[0,1,1]⟩,⟨[fr91,fr122,fr78],[0,1,1]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr5,fr6,fr143,fr98,fr123,fr110,fr130,fr137,fr131],[3,2835948,21981566,22977620,7540710,6635418,756057,4347540,33876982,26196260,19574788,1045304,15653154,1859475,715734,295635]⟩,⟨[fr91,fr78,fr155],[0,(-1),1]⟩,⟨[fr91,fr78,fr156],[0,(-1),1]⟩,⟨[fr91,fr78,fr158],[0,1,(-1)]⟩,⟨[fr91,fr78,fr159],[0,1,(-1)]⟩,⟨[fr91,fr78,fr160],[0,1,(-1)]⟩,⟨[fr91,fr78,fr161],[0,1,(-1)]⟩,⟨[fr91,fr78,fr122],[0,1,1]⟩,⟨[fr91,fr158,fr155],[0,(-1),1]⟩,⟨[fr91,fr158,fr156],[0,(-1),1]⟩,⟨[fr91,fr158,fr78],[0,(-1),1]⟩,⟨[fr91,fr1,fr92,fr35,fr2,fr3,fr102,fr4,fr5,fr98,fr110,fr158,fr81,fr127,fr166,fr167],[3,2835948,1859475,48177826,49173880,8586014,7680722,756057,4347540,19574788,15653154,522652,715734,295635,26196260,18515538]⟩,⟨[fr91,fr158,fr159],[0,1,(-1)]⟩,⟨[fr91,fr158,fr160],[0,1,(-1)]⟩,⟨[fr91,fr158,fr161],[0,1,(-1)]⟩,⟨[fr91,fr158,fr122],[0,1,1]⟩,⟨[fr91,fr159,fr155],[0,(-1),1]⟩,⟨[fr91,fr159,fr156],[0,(-1),1]⟩,⟨[fr91,fr159,fr78],[0,(-1),1]⟩,⟨[fr91,fr159,fr158],[0,(-1),1]⟩,⟨[fr91,fr159,fr160],[0,1,(-1)]⟩,⟨[fr91,fr159,fr161],[0,1,(-1)]⟩,⟨[fr91,fr159,fr122],[0,1,1]⟩,⟨[fr91,fr160,fr155],[0,(-1),1]⟩,⟨[fr91,fr160,fr156],[0,(-1),1]⟩,⟨[fr91,fr160,fr78],[0,(-1),1]⟩,⟨[fr91,fr160,fr158],[0,(-1),1]⟩]
private theorem frk5:FQ.allOk 15 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr91,fr160,fr159],[0,(-1),1]⟩,⟨[fr91,fr1,fr92,fr2,fr3,fr102,fr4,fr5,fr110,fr160,fr15,fr129,fr174,fr167,fr175,fr49],[3,2835948,1859475,29599092,8586014,7680722,756057,4347540,15653154,522652,715734,295635,67752614,18515538,41556354,19574788]⟩,⟨[fr91,fr1,fr92,fr35,fr2,fr3,fr4,fr5,fr98,fr110,fr160,fr15,fr129,fr167,fr178,fr179],[1,945316,619825,10938794,34312978,301764,252019,1449180,16765892,5217718,(-1105903),238578,98545,6171846,13852568,7680722]⟩,⟨[fr91,fr1,fr92,fr21,fr3,fr102,fr4,fr5,fr98,fr110,fr160,fr15,fr129,fr167,fr178,fr180],[4,3781264,2479300,388742788,76349156,75142100,1008076,5796720,155237956,20870872,(-15528415),954312,394180,24687384,99829484,194703412]⟩,⟨[fr91,fr1,fr92,fr2,fr3,fr102,fr4,fr5,fr98,fr110,fr160,fr15,fr129,fr167,fr181,fr182],[2,1890632,1239650,58427747,2060415,1456887,504038,2898360,27704236,10435436,4714478,477156,197090,12343692,13800579,24791362]⟩,⟨[fr91,fr168,fr33],[0,1,1]⟩,⟨[fr91,fr160,fr161],[0,1,(-1)]⟩,⟨[fr91,fr160,fr122],[0,1,1]⟩,⟨[fr91,fr161,fr155],[0,(-1),1]⟩,⟨[fr91,fr161,fr156],[0,(-1),1]⟩,⟨[fr91,fr161,fr78],[0,(-1),1]⟩,⟨[fr91,fr161,fr158],[0,(-1),1]⟩,⟨[fr91,fr161,fr159],[0,(-1),1]⟩,⟨[fr91,fr161,fr160],[0,(-1),1]⟩,⟨[fr91,fr161,fr122],[0,1,1]⟩,⟨[fr91,fr122,fr155],[0,1,1]⟩,⟨[fr91,fr122,fr156],[0,1,1]⟩,⟨[fr91,fr122,fr78],[0,1,1]⟩,⟨[fr91,fr122,fr158],[0,1,1]⟩,⟨[fr91,fr122,fr159],[0,1,1]⟩,⟨[fr91,fr122,fr160],[0,1,1]⟩,⟨[fr91,fr122,fr161],[0,1,1]⟩,⟨[fr91,fr203,fr155],[0,1,1]⟩,⟨[fr91,fr203,fr156],[0,1,1]⟩,⟨[fr91,fr203,fr78],[0,1,1]⟩,⟨[fr91,fr203,fr158],[0,1,1]⟩,⟨[fr91,fr203,fr159],[0,1,1]⟩,⟨[fr91,fr203,fr160],[0,1,1]⟩,⟨[fr91,fr203,fr161],[0,1,1]⟩,⟨[fr91,fr203,fr155],[0,1,1]⟩,⟨[fr91,fr203,fr156],[0,1,1]⟩,⟨[fr91,fr203,fr78],[0,1,1]⟩,⟨[fr91,fr203,fr158],[0,1,1]⟩,⟨[fr91,fr203,fr159],[0,1,1]⟩,⟨[fr91,fr203,fr160],[0,1,1]⟩,⟨[fr91,fr203,fr161],[0,1,1]⟩]
private theorem frk6:FQ.allOk 15 frc6=true:=by decide +kernel
private noncomputable def frc7:List FQ.C:=[⟨[fr91,fr203,fr155],[0,1,1]⟩,⟨[fr91,fr203,fr156],[0,1,1]⟩,⟨[fr91,fr203,fr78],[0,1,1]⟩,⟨[fr91,fr203,fr158],[0,1,1]⟩,⟨[fr91,fr203,fr159],[0,1,1]⟩,⟨[fr91,fr203,fr160],[0,1,1]⟩,⟨[fr91,fr203,fr161],[0,1,1]⟩,⟨[fr91,fr203,fr155],[0,1,1]⟩,⟨[fr91,fr203,fr156],[0,1,1]⟩,⟨[fr91,fr203,fr78],[0,1,1]⟩,⟨[fr91,fr203,fr158],[0,1,1]⟩,⟨[fr91,fr203,fr159],[0,1,1]⟩,⟨[fr91,fr203,fr160],[0,1,1]⟩,⟨[fr91,fr203,fr161],[0,1,1]⟩,⟨[fr91,fr203,fr155],[0,1,1]⟩,⟨[fr91,fr203,fr156],[0,1,1]⟩,⟨[fr91,fr203,fr78],[0,1,1]⟩,⟨[fr91,fr203,fr158],[0,1,1]⟩,⟨[fr91,fr203,fr159],[0,1,1]⟩,⟨[fr91,fr203,fr160],[0,1,1]⟩,⟨[fr91,fr203,fr161],[0,1,1]⟩,⟨[fr211,fr1,fr20,fr35,fr3,fr215,fr5,fr226,fr6,fr227,fr8,fr9,fr16,fr25,fr224,fr222],[60,5765235840,3713941560,137071782815,2256086700,38664963300,8703538140,1751458140,7362953160,1751458140,22499539560,27851066700,(-13568105920),1849387320,104680258,599808933]⟩,⟨[fr229,fr92,fr74,fr2,fr93,fr3,fr4,fr5,fr43,fr23,fr86,fr96,fr97,fr98,fr99,fr100],[4,247596104,1076068910,6347980672,1209156007,150405780,55528987,580235876,45381589,45381589,2372930297,384349056,2939429668,6668032579,123292488,2327548708]⟩,⟨[fr229,fr92,fr35,fr2,fr21,fr47,fr3,fr102,fr4,fr5,fr23,fr96,fr97,fr105,fr99,fr230],[30,1856970780,41599365600,13844689818,7426618616,9574410982,14004177654,12876134304,756829320,4351769070,6272687660,2882617920,18826689174,402379167,924693660,15847098642]⟩,⟨[fr229,fr92,fr21,fr47,fr3,fr102,fr4,fr5,fr23,fr96,fr97,fr98,fr16,fr108,fr230,fr231],[48,2971153248,67352763662,48585490822,33495495330,31690625970,1210926912,6962830512,10036300256,4612188672,96655569180,11114929542,10626741777,1479509856,58621791078,55444055418]⟩,⟨[fr229,fr92,fr35,fr2,fr3,fr102,fr4,fr5,fr6,fr23,fr96,fr98,fr16,fr108,fr230,fr232],[12,742788312,20929932856,11288590204,4346558450,3895341110,302731728,1740707628,193279674,2573501622,1153047168,1985376442,643027753,369877464,2573501622,6275563058]⟩,⟨[fr229,fr92,fr2,fr3,fr43,fr79,fr31,fr46,fr23,fr96,fr98,fr117,fr234,fr119,fr118,fr82],[2,123798052,4952721088,75202890,50455288,235312830,290117938,287622962,50455288,192174528,3018628834,857833874,194882506,2124217074,61646244,503289775]⟩,⟨[fr229,fr92,fr35,fr2,fr3,fr43,fr31,fr46,fr23,fr96,fr97,fr98,fr117,fr119,fr120,fr121],[2,123798052,40430324,4717408258,75202890,50455288,290117938,522935792,50455288,192174528,194882506,2783316004,1052716380,2124217074,318351043,61646244]⟩,⟨[fr229,fr92,fr35,fr2,fr3,fr43,fr31,fr46,fr23,fr96,fr97,fr98,fr117,fr119,fr122,fr108],[2,123798052,40430324,4717408258,75202890,50455288,290117938,522935792,50455288,192174528,194882506,2783316004,1052716380,2124217074,318351043,61646244]⟩,⟨[fr229,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr13,fr237,fr124,fr238],[2,192174528,2115890436,876064430,510083824,434880934,50455288,290117938,674301656,2471569074,657400604,71370272,123798052,880394369,61646244,880394369]⟩,⟨[fr229,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr240,fr128,fr134,fr238],[2,192174528,2115890436,876064430,510083824,434880934,50455288,290117938,674301656,2471569074,657400604,71370272,880394369,123798052,61646244,880394369]⟩,⟨[fr229,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr128,fr137,fr238,fr237],[2,192174528,2115890436,876064430,510083824,434880934,50455288,290117938,674301656,2471569074,657400604,71370272,123798052,61646244,880394369,880394369]⟩,⟨[fr229,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr128,fr137,fr238,fr240],[2,192174528,2115890436,876064430,510083824,434880934,50455288,290117938,674301656,2471569074,657400604,71370272,123798052,61646244,880394369,880394369]⟩,⟨[fr229,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr128,fr137,fr238,fr241],[2,192174528,2115890436,876064430,510083824,434880934,50455288,290117938,674301656,2471569074,657400604,71370272,123798052,61646244,880394369,880394369]⟩,⟨[fr229,fr35,fr2,fr3,fr102,fr4,fr5,fr143,fr96,fr98,fr123,fr149,fr239,fr109,fr244,fr238],[1,1236840794,517159841,255041912,217440467,25227644,145058969,313634383,96087264,149804726,35685136,258023202,61899026,188556631,30823122,154368392]⟩,⟨[fr229,fr21,fr29,fr47,fr3,fr102,fr97,fr153,fr245,fr155],[0,14,6,1,2,2,2,5,(-1),1]⟩]
private theorem frk7:FQ.allOk 15 frc7=true:=by decide +kernel
private noncomputable def frc8:List FQ.C:=[⟨[fr229,fr21,fr29,fr47,fr3,fr102,fr97,fr153,fr245,fr156],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr229,fr1,fr21,fr47,fr3,fr102,fr4,fr5,fr23,fr97,fr98,fr153,fr245,fr78,fr13,fr157],[6,576523584,24590278288,3763017377,6497105892,6271497222,151365864,870353814,1254537532,6885084612,8319873120,9240675903,(-5017554909),2483427210,371394156,184938732]⟩,⟨[fr229,fr21,fr29,fr47,fr3,fr102,fr97,fr245,fr158,fr162],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr229,fr1,fr92,fr2,fr21,fr3,fr4,fr31,fr23,fr97,fr246,fr245,fr158,fr81,fr164,fr165],[12,1153047168,742788312,66987052,2130610848,10912342360,302731728,1740707628,1348603312,6858281232,5230562510,(-6579165822),1310638453,369877464,21870308750,21469764808]⟩,⟨[fr229,fr1,fr92,fr35,fr2,fr21,fr3,fr102,fr4,fr79,fr97,fr245,fr158,fr81,fr168,fr247],[10,960872640,618990260,13866455200,4614896606,384643652,4668059218,4292044768,252276440,6272687660,5314690418,(-5282366214),1058820049,308231220,1450589690,5282366214]⟩,⟨[fr229,fr1,fr35,fr2,fr21,fr47,fr3,fr102,fr4,fr5,fr23,fr97,fr245,fr159,fr13,fr26],[30,2882617920,41599365600,13844689818,7426618616,9574410982,14004177654,12876134304,756829320,4351769070,6272687660,15944071254,(-15847098642),3176460147,1856970780,924693660]⟩,⟨[fr229,fr74,fr21,fr29,fr47,fr3,fr102,fr97,fr245,fr160,fr171],[0,10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr229,fr21,fr47,fr3,fr102,fr97,fr98,fr245,fr160,fr172,fr173],[0,14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fr229,fr74,fr97,fr245,fr160,fr175,fr59,fr177],[0,10,12,(-6),1,10,(-6),2]⟩,⟨[fr229,fr21,fr3,fr102,fr97,fr98,fr245,fr160,fr247,fr180,fr65],[0,56,8,8,8,24,(-4),(-1),4,20,24]⟩,⟨[fr229,fr1,fr92,fr21,fr3,fr102,fr4,fr79,fr97,fr245,fr160,fr15,fr168,fr247,fr180,fr66],[24,2306094336,1485576624,15690813904,14895259408,13992824728,605463456,15054450384,16447174288,(-14523637556),2079678457,739754928,3481415256,14523637556,9229793212,33279492480]⟩,⟨[fr229,fr1,fr92,fr35,fr2,fr3,fr4,fr79,fr245,fr110,fr160,fr15,fr247,fr182,fr49,fr28],[36,3459141504,2228364936,51369828410,62967711276,1353652020,618077246,19680496196,(-8389658408),2120834420,6468467167,1109632392,9840248098,53134299812,60420727512,290117938]⟩,⟨[fr229,fr1,fr21,fr3,fr4,fr6,fr23,fr97,fr248,fr245,fr185,fr161,fr13,fr121,fr28,fr171],[72,6918283008,234659319544,2707304040,1236154492,78680964980,39347319124,3827271222,15632352897,10450918947,79038363861,(-13630215572),4456729872,2219264784,580235876,118372009717]⟩,⟨[fr229,fr1,fr21,fr3,fr4,fr98,fr245,fr187,fr110,fr161,fr13,fr121,fr28,fr173,fr167,fr188],[144,13836566016,846626603668,5414608080,2472308984,1088309513716,5802358760,268036071764,1159349609520,(-319011469135),8913459744,4438529568,1160471752,346758056548,78721984784,1167004151964]⟩,⟨[fr229,fr1,fr35,fr2,fr3,fr98,fr245,fr110,fr161,fr13,fr121,fr28,fr173,fr167,fr189,fr190],[4,384349056,837690096,13709826532,150405780,6713414168,504552880,3109122564,702910535,247596104,123292488,100910576,1499969304,1499969304,8587588916,1236154492]⟩,⟨[fr229,fr1,fr35,fr2,fr3,fr43,fr98,fr245,fr110,fr161,fr13,fr121,fr173,fr167,fr189,fr191],[4,384349056,1241332400,10581598676,150405780,100910576,6713414168,100910576,2301837956,400178807,247596104,123292488,2307253912,2509075064,4147523572,580235876]⟩,⟨[fr229,fr1,fr3,fr4,fr46,fr97,fr98,fr248,fr245,fr161,fr13,fr121,fr28,fr192,fr247,fr175],[144,13836566016,5414608080,2472308984,162644546187,7654542444,79038363861,110303069655,178978565616,(-27260431144),8913459744,4438529568,1160471752,83922561403,157733002109,236744019434]⟩,⟨[fr229,fr1,fr35,fr3,fr43,fr46,fr98,fr245,fr187,fr110,fr161,fr13,fr121,fr28,fr192,fr178],[18,1729570752,47101201721,676826010,309038623,27067571371,3142792385,1034333468,5009290142,31555903122,(-4025631139),1114182468,554816196,145058969,17227323273,14231460994]⟩,⟨[fr229,fr1,fr21,fr47,fr3,fr31,fr98,fr245,fr185,fr110,fr161,fr13,fr121,fr33,fr249,fr171],[4,384349056,14692012319,705377475,150405780,1254537532,379253083,(-200824595),5256543351,1698367614,(-939433814),247596104,123292488,674301656,50455288,5167328997]⟩,⟨[fr229,fr1,fr3,fr31,fr98,fr245,fr110,fr161,fr13,fr121,fr33,fr250,fr249,fr173,fr195,fr49],[62,5957410368,2331289590,19445331746,49602338192,117616115504,267782491470,(-44370828247),3837739612,1911033564,10451675668,79985941734,3763017377,43616257686,5961920826,54455581412]⟩,⟨[fr229,fr29,fr98,fr245,fr110,fr161,fr249,fr173,fr195,fr58,fr59],[0,2,40,40,80,(-10),1,40,2,(-42),30]⟩,⟨[fr229,fr1,fr35,fr2,fr3,fr31,fr98,fr245,fr110,fr161,fr13,fr121,fr33,fr250,fr173,fr196],[2,192174528,671121488,6854913266,75202890,627268766,3356707084,759376809,2568762020,(-217440467),123798052,61646244,337150828,759376809,2013914341,50455288]⟩,⟨[fr229,fr1,fr2,fr47,fr3,fr31,fr248,fr245,fr110,fr161,fr13,fr121,fr33,fr197,fr251,fr49],[6,576523584,5921012546,368147658,225608670,1881806298,3407404584,9097236774,7714880418,(-1409150721),371394156,184938732,1011452484,2899986808,75682932,14483766700]⟩,⟨[fr229,fr74,fr2,fr185,fr252,fr58,fr59],[0,2,1,1,1,(-3),1]⟩,⟨[fr229,fr1,fr35,fr2,fr3,fr31,fr98,fr248,fr245,fr110,fr161,fr13,fr121,fr33,fr253,fr254],[6,576523584,12348104146,4765368,225608670,1881806298,10070121252,5793763762,15888166650,11751303458,(-2165980041),371394156,184938732,1011452484,2249953956,151365864]⟩,⟨[fr229,fr1,fr35,fr2,fr3,fr31,fr98,fr248,fr245,fr110,fr161,fr13,fr121,fr33,fr253,fr254],[6,576523584,12348104146,4765368,225608670,1881806298,10070121252,5793763762,15888166650,11751303458,(-2165980041),371394156,184938732,1011452484,2249953956,151365864]⟩,⟨[fr229,fr1,fr92,fr35,fr2,fr3,fr43,fr23,fr98,fr248,fr245,fr185,fr110,fr122,fr202,fr28],[54,5188712256,3342547404,54799608710,29578152477,2030478030,927115869,9840248098,48846777730,25664527956,70256336174,7986016360,66204787378,12076893417,1664448588,435176907]⟩,⟨[fr229,fr1,fr92,fr35,fr2,fr21,fr3,fr31,fr245,fr185,fr110,fr122,fr202,fr33,fr250,fr249],[2,192174528,123798052,2264758278,1180127720,1677362572,75202890,627268766,760809202,1258517414,2571626806,469716907,61646244,337150828,508532762,25227644]⟩,⟨[fr229,fr1,fr92,fr2,fr3,fr31,fr98,fr248,fr185,fr187,fr110,fr122,fr202,fr33,fr197,fr251],[12,1153047168,742788312,15008411153,451217340,3763612596,8762862867,504552880,4259571118,2786980486,15429760836,2818301442,369877464,2022904968,2633587555,151365864]⟩,⟨[fr229,fr1,fr92,fr35,fr2,fr3,fr31,fr98,fr248,fr245,fr110,fr122,fr202,fr33,fr253,fr254],[6,576523584,371394156,12348104146,4765368,225608670,1881806298,10070121252,5793763762,15888166650,11751303458,2165980041,184938732,1011452484,2249953956,151365864]⟩,⟨[fr229,fr1,fr92,fr35,fr2,fr3,fr31,fr98,fr248,fr245,fr110,fr122,fr202,fr33,fr253,fr254],[6,576523584,371394156,12348104146,4765368,225608670,1881806298,10070121252,5793763762,15888166650,11751303458,2165980041,184938732,1011452484,2249953956,151365864]⟩,⟨[fr229,fr1,fr92,fr35,fr2,fr3,fr43,fr23,fr98,fr248,fr245,fr185,fr110,fr108,fr203,fr28],[54,5188712256,3342547404,54799608710,29578152477,2030478030,927115869,9840248098,48846777730,25664527956,70256336174,7986016360,66204787378,1664448588,12076893417,435176907]⟩,⟨[fr229,fr1,fr92,fr35,fr2,fr21,fr3,fr31,fr245,fr185,fr110,fr108,fr203,fr33,fr250,fr249],[2,192174528,123798052,2264758278,1180127720,1677362572,75202890,627268766,760809202,1258517414,2571626806,61646244,469716907,337150828,508532762,25227644]⟩,⟨[fr229,fr1,fr92,fr2,fr3,fr31,fr98,fr248,fr185,fr187,fr110,fr108,fr203,fr33,fr197,fr251],[12,1153047168,742788312,15008411153,451217340,3763612596,8762862867,504552880,4259571118,2786980486,15429760836,369877464,2818301442,2022904968,2633587555,151365864]⟩,⟨[fr229,fr1,fr92,fr35,fr2,fr3,fr31,fr98,fr248,fr245,fr110,fr108,fr203,fr33,fr253,fr254],[6,576523584,371394156,12348104146,4765368,225608670,1881806298,10070121252,5793763762,15888166650,11751303458,184938732,2165980041,1011452484,2249953956,151365864]⟩,⟨[fr229,fr1,fr92,fr35,fr2,fr3,fr31,fr98,fr248,fr245,fr110,fr108,fr203,fr33,fr253,fr254],[6,576523584,371394156,12348104146,4765368,225608670,1881806298,10070121252,5793763762,15888166650,11751303458,184938732,2165980041,1011452484,2249953956,151365864]⟩]
private theorem frk8:FQ.allOk 15 frc8=true:=by decide +kernel
private noncomputable def frc9:List FQ.C:=[⟨[fr229,fr92,fr35,fr2,fr21,fr3,fr102,fr4,fr5,fr23,fr246,fr245,fr204,fr111,fr26,fr205],[30,1856970780,51173776582,4270278836,7426618616,23578588636,3301723322,756829320,4351769070,6272687660,9574410982,(-15847098642),(-18826689174),(-2882617920),924693660,3176460147]⟩,⟨[fr229,fr35,fr2,fr21,fr3,fr102,fr4,fr5,fr6,fr23,fr245,fr204,fr111,fr26,fr206,fr13],[10,13866455200,4614896606,5667009866,4668059218,4292044768,252276440,1450589690,9574410982,5282366214,(-5282366214),(-6275563058),(-960872640),308231220,1058820049,618990260]⟩,⟨[fr229,fr92,fr35,fr2,fr3,fr4,fr5,fr31,fr23,fr248,fr245,fr185,fr204,fr111,fr26,fr207],[42,2599759092,65072953574,36584174712,1579260690,1059561048,396326310,5696150388,4984329132,6833841734,15517196070,16376629908,21713536558,(-4035665088),1294571124,4566249807]⟩,⟨[fr229,fr92,fr35,fr2,fr21,fr3,fr102,fr4,fr5,fr23,fr246,fr245,fr112,fr113,fr26,fr208],[30,1856970780,51173776582,4270278836,7426618616,23578588636,3301723322,756829320,4351769070,6272687660,9574410982,(-15847098642),(-17865816534),960872640,924693660,3176460147]⟩,⟨[fr229,fr35,fr2,fr47,fr3,fr102,fr4,fr5,fr23,fr248,fr185,fr112,fr113,fr26,fr209,fr13],[18,26915660155,11946950691,2104509789,4205373396,3528547386,454097592,2611061442,3763612596,1956040795,3083140404,472865270,576523584,554816196,(-192690510),1114182468]⟩,⟨[fr229,fr92,fr35,fr3,fr5,fr43,fr31,fr23,fr98,fr248,fr245,fr185,fr112,fr113,fr26,fr210],[2,123798052,2990788406,75202890,12216740,50455288,277901198,232911712,372581244,539623322,1436413542,687803532,1636225846,64058176,61646244,318351043]⟩,⟨[fr229,fr92,fr35,fr2,fr21,fr47,fr3,fr102,fr4,fr5,fr23,fr96,fr245,fr185,fr115,fr26],[3,185697078,4159936560,2231525021,2436773940,110385059,765125736,652321401,75682932,435176907,627268766,99704953,(-737653825),1058820049,188556839,92469366]⟩,⟨[fr255,fr1,fr2,fr3,fr102,fr12,fr4,fr5,fr6,fr7,fr8,fr9,fr11,fr13,fr14,fr47],[2,140110130,835061329,7019,7019,20000,50189170,272893284,39077649,1089236061,39070630,1630342315,(-937902188),83588564,26447390,61562260]⟩,⟨[fr255,fr1,fr2,fr3,fr102,fr4,fr5,fr6,fr7,fr8,fr9,fr11,fr13,fr14,fr97,fr129],[2,140110130,835061329,7019,7019,50189170,272893284,39077649,1089236061,39070630,1630342315,(-937902188),83588564,26447390,20000,61562260]⟩,⟨[fr255,fr11,fr16],[0,4,(-1)]⟩,⟨[fr255,fr11,fr16],[0,4,(-1)]⟩,⟨[fr255,fr11,fr17],[0,4,1]⟩,⟨[fr255,fr11,fr18],[0,(-4),1]⟩,⟨[fr255,fr11,fr18],[0,(-4),1]⟩,⟨[fr255,fr11,fr19],[0,(-4),1]⟩,⟨[fr255,fr16,fr11],[0,(-1),4]⟩,⟨[fr255,fr16,fr11],[0,(-1),4]⟩,⟨[fr255,fr1,fr92,fr2,fr12,fr37,fr31,fr32,fr9,fr16,fr121,fr186,fr33,fr66,fr70],[4,280220260,167177128,4004849224,40000,2256599344,1128299672,156254444,3260726744,(-468958113),52894780,123124520,582513104,156282520,100378340]⟩,⟨[fr255,fr1,fr92,fr74,fr2,fr12,fr31,fr32,fr9,fr16,fr121,fr186,fr33,fr76,fr77],[4,280220260,167177128,2100316824,4004849224,40000,1128299672,156254444,3260726744,(-468958113),52894780,123124520,582513104,100378340,2256599344]⟩,⟨[fr255,fr16,fr17],[0,1,1]⟩,⟨[fr255,fr16,fr18],[0,(-1),1]⟩,⟨[fr255,fr16,fr18],[0,(-1),1]⟩,⟨[fr255,fr16,fr19],[0,(-1),1]⟩,⟨[fr255,fr78,fr11],[0,(-1),4]⟩,⟨[fr255,fr78,fr11],[0,(-1),4]⟩,⟨[fr255,fr78,fr16],[0,(-1),1]⟩,⟨[fr255,fr78,fr16],[0,(-1),1]⟩,⟨[fr255,fr78,fr18],[0,(-1),1]⟩,⟨[fr255,fr78,fr18],[0,(-1),1]⟩,⟨[fr255,fr78,fr19],[0,(-1),1]⟩,⟨[fr255,fr82,fr11],[0,1,4]⟩,⟨[fr255,fr82,fr11],[0,1,4]⟩,⟨[fr255,fr82,fr16],[0,1,1]⟩,⟨[fr255,fr82,fr16],[0,1,1]⟩,⟨[fr255,fr82,fr18],[0,1,1]⟩,⟨[fr255,fr82,fr18],[0,1,1]⟩]
private theorem frk9:FQ.allOk 15 frc9=true:=by decide +kernel
private noncomputable def frc10:List FQ.C:=[⟨[fr255,fr82,fr19],[0,1,1]⟩,⟨[fr255,fr85,fr11],[0,1,(-4)]⟩,⟨[fr255,fr85,fr11],[0,1,(-4)]⟩,⟨[fr255,fr85,fr16],[0,1,(-1)]⟩,⟨[fr255,fr85,fr16],[0,1,(-1)]⟩,⟨[fr255,fr85,fr17],[0,1,1]⟩,⟨[fr255,fr1,fr92,fr74,fr2,fr3,fr102,fr12,fr4,fr31,fr86,fr32,fr87,fr85,fr274,fr170],[12,840660780,501531384,4901572384,14330607424,2095700536,2095700536,120000,301135020,1637359704,3495078624,11650321652,8865498568,2255067207,158684340,369373560]⟩,⟨[fr255,fr1,fr92,fr74,fr2,fr3,fr102,fr4,fr31,fr86,fr32,fr87,fr85,fr274,fr97,fr129],[12,840660780,501531384,4901572384,14330607424,2095700536,2095700536,301135020,1637359704,3495078624,11650321652,8865498568,2255067207,158684340,120000,369373560]⟩,⟨[fr255,fr1,fr92,fr74,fr2,fr3,fr102,fr12,fr4,fr5,fr86,fr32,fr87,fr274,fr19,fr101],[12,840660780,501531384,535279840,19788473104,1004127400,1004127400,120000,301135020,1637359704,6769798032,16016614196,7773925432,158684340,1885693647,369373560]⟩]
private theorem frk10:FQ.allOk 15 frc10=true:=by decide +kernel
private noncomputable def frc11:List FQ.C:=[⟨[fr0,fr53,fr54,fr55],[0,1,1,1]⟩,⟨[fr0,fr1,fr20,fr21,fr3,fr30,fr56,fr31,fr32,fr9,fr16,fr25,fr26,fr45,fr33,fr41,fr57],[55,51992380,34090375,114199700,16597020,188484745,100420540,169725765,209869140,413227310,(-116575925),13121790,5419975,2710793,90020865,2864333,100420540]⟩,⟨[fr0,fr1,fr20,fr2,fr22,fr3,fr5,fr6,fr7,fr53,fr8,fr9,fr16,fr25,fr26,fr41,fr61],[2,1890632,1239650,18623345,25455039,603528,2898360,26353209,5645725,20161520,16525588,240304,(-4731996),477156,197090,252019,20161520]⟩,⟨[fr0,fr1,fr20,fr29,fr3,fr5,fr56,fr6,fr32,fr8,fr9,fr16,fr25,fr26,fr41,fr62,fr63],[2,1890632,1239650,1185969,603528,2898360,18966229,7044096,12477419,9693894,240304,(-4731996),477156,197090,252019,20161520,18966229]⟩,⟨[fr91,fr92,fr2,fr93,fr3,fr4,fr5,fr94,fr46,fr95,fr86,fr96,fr97,fr98,fr99,fr100,fr101],[2,1239650,35093158,8845339,603528,504035,2898360,3,5827542,3,6516141,1890632,16142556,27704239,477156,12343680,197090]⟩,⟨[fr91,fr92,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr96,fr97,fr98,fr105,fr99,fr107,fr101],[1,619825,18479230,16370140,3181970,4608422,4306658,252019,1449180,2057282,945316,6206102,13852118,233147,238578,5239252,98545]⟩,⟨[fr91,fr92,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr96,fr97,fr105,fr99,fr107,fr104],[1,619825,13852118,4627112,2518022,3181970,4608422,4306658,252019,1449180,2057282,945316,6206102,331692,238578,5239252,98545]⟩,⟨[fr91,fr92,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr96,fr97,fr16,fr108,fr104,fr107],[1,619825,13852118,4627112,2518022,3181970,4608422,4306658,252019,1449180,2057282,945316,6206102,1047426,238578,98545,5239252]⟩,⟨[fr91,fr92,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr16,fr108,fr109,fr107,fr111,fr104],[1,619825,13852118,4627112,2518022,3181970,4608422,4306658,252019,1449180,2057282,1047426,238578,6206102,5239252,(-945316),98545]⟩,⟨[fr91,fr92,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr16,fr108,fr107,fr112,fr113,fr104],[3,1859475,41556354,13881336,7554066,9545910,13825266,12919974,756057,4347540,6171846,3142278,715734,15717756,(-17672990),945316,295635]⟩,⟨[fr91,fr92,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr16,fr108,fr107,fr114,fr115,fr104],[1,619825,13852118,4627112,2518022,3181970,4608422,4306658,252019,1449180,2057282,1047426,238578,5239252,5260786,945316,98545]⟩,⟨[fr91,fr92,fr2,fr3,fr94,fr79,fr31,fr46,fr95,fr96,fr97,fr98,fr117,fr119,fr118,fr82,fr104],[1,619825,23838634,301764,252019,107693,1449180,2409736,252019,945316,891368,14104137,5163770,10704950,238578,2325675,98545]⟩,⟨[fr91,fr92,fr35,fr2,fr3,fr94,fr31,fr46,fr95,fr96,fr97,fr98,fr117,fr119,fr120,fr121,fr104],[1,619825,107693,23730941,301764,252019,1449180,2517429,252019,945316,891368,13996444,5163770,10704950,1609941,238578,98545]⟩,⟨[fr91,fr92,fr35,fr2,fr3,fr94,fr31,fr46,fr95,fr96,fr97,fr98,fr117,fr119,fr122,fr108,fr104],[1,619825,107693,23730941,301764,252019,1449180,2517429,252019,945316,891368,13996444,5163770,10704950,1609941,238578,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr13,fr132,fr124,fr133,fr127],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,13098130,715734,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr132,fr124,fr133,fr128,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,13098130,715734,13098130,1859475,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr132,fr124,fr133,fr128,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,13098130,715734,13098130,1859475,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr132,fr124,fr133,fr130,fr131],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,13098130,715734,13098130,1859475,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr13,fr124,fr133,fr132,fr127],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr13,fr124,fr133,fr132,fr127],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr132,fr124,fr133,fr128,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,13098130,715734,13098130,1859475,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr132,fr124,fr133,fr128,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,13098130,715734,13098130,1859475,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr132,fr124,fr133,fr130,fr131],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,13098130,715734,13098130,1859475,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr136,fr128,fr134,fr133,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,13098130,1859475,715734,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr136,fr128,fr134,fr133,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,13098130,1859475,715734,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr136,fr134,fr133,fr130,fr131],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,13098130,715734,13098130,1859475,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr128,fr134,fr133,fr132,fr127],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr128,fr134,fr133,fr136,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr128,fr134,fr133,fr132,fr127],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr128,fr134,fr133,fr136,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr136,fr128,fr134,fr133,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,13098130,1859475,715734,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr136,fr134,fr133,fr130,fr131],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,13098130,715734,13098130,1859475,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr128,fr137,fr133,fr132,fr127],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr128,fr137,fr133,fr136,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr128,fr137,fr133,fr132,fr127],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr128,fr137,fr133,fr136,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
private noncomputable def frc12:List FQ.C:=[⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr128,fr137,fr133,fr142,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr142,fr137,fr133,fr130,fr131],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,13098130,715734,13098130,1859475,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr130,fr137,fr133,fr132,fr127],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr130,fr137,fr133,fr136,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr130,fr137,fr133,fr132,fr127],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr130,fr137,fr133,fr136,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr130,fr137,fr133,fr142,fr129],[3,2835948,31802024,13157162,7540710,6635418,756057,4347540,9820458,36739366,9754330,1045304,1859475,715734,13098130,13098130,295635]⟩,⟨[fr91,fr21,fr29,fr106,fr3,fr102,fr97,fr153,fr154,fr155],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr91,fr21,fr29,fr106,fr3,fr102,fr97,fr153,fr154,fr156],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr91,fr1,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr98,fr153,fr154,fr78,fr13,fr157,fr104],[3,2835948,123027340,18785525,32304496,31399204,756057,4347540,6171846,34261588,41556354,46198075,(-24957371),12381893,1859475,715734,295635]⟩,⟨[fr91,fr21,fr29,fr106,fr3,fr102,fr97,fr154,fr158,fr162],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr91,fr1,fr92,fr2,fr21,fr3,fr4,fr31,fr95,fr97,fr163,fr154,fr158,fr81,fr127,fr164,fr165],[1,945316,619825,3318,1869038,9073648,252019,1449180,1091162,5736490,4385942,(-5477104),1087068,238578,98545,18238060,17841640]⟩,⟨[fr91,fr1,fr92,fr35,fr2,fr21,fr3,fr102,fr4,fr79,fr97,fr154,fr158,fr81,fr127,fr168,fr169],[1,945316,619825,13852118,4627112,460740,4608422,4306658,252019,6171846,5260786,(-5239252),1047426,238578,98545,1449180,5239252]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr154,fr159,fr13,fr26,fr170],[1,945316,13852118,4627112,2518022,3181970,4608422,4306658,252019,1449180,2057282,5260786,(-5239252),1047426,619825,238578,98545]⟩,⟨[fr91,fr74,fr21,fr29,fr106,fr3,fr102,fr97,fr154,fr160,fr171],[0,10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr91,fr21,fr106,fr3,fr102,fr97,fr98,fr154,fr160,fr172,fr173],[0,14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fr91,fr74,fr97,fr154,fr160,fr175,fr176,fr177],[0,10,12,(-6),1,10,(-6),2]⟩,⟨[fr91,fr21,fr3,fr102,fr97,fr98,fr154,fr160,fr169,fr180,fr65],[0,56,8,8,8,24,(-4),(-1),4,20,24]⟩,⟨[fr91,fr1,fr92,fr21,fr3,fr102,fr4,fr79,fr97,fr154,fr160,fr15,fr129,fr168,fr169,fr180,fr66],[3,2835948,1859475,19890668,18452378,17547086,756057,18515538,20409470,(-18031312),2563889,715734,295635,4347540,18031312,11567780,41556354]⟩,⟨[fr91,fr1,fr92,fr35,fr2,fr3,fr4,fr79,fr154,fr110,fr160,fr15,fr129,fr169,fr182,fr49,fr183],[4,3781264,2479300,57018672,70188344,1207056,686036,21466984,(-9123292),2624288,7148133,954312,394180,10733492,59168580,67063568,322040]⟩,⟨[fr91,fr1,fr21,fr3,fr4,fr6,fr95,fr97,fr184,fr154,fr185,fr161,fr13,fr121,fr186,fr183,fr171],[1,945316,32453866,301764,171509,10948196,5438314,452660,2200575,1565961,10945361,(-1911003),619825,238578,98545,80510,16455243]⟩,⟨[fr91,fr1,fr21,fr3,fr4,fr98,fr154,fr187,fr110,fr161,fr13,fr121,fr186,fr183,fr173,fr167,fr188],[2,1890632,117216544,603528,343018,150748328,805100,37168500,160719636,(-44228245),1239650,477156,197090,161020,47901992,10733492,161624956]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr98,fr154,fr110,fr161,fr13,fr121,fr186,fr183,fr173,fr167,fr189,fr190],[4,3781264,7991908,137251912,1207056,67063568,5040380,30951632,7037395,2479300,954312,394180,1008076,14606624,14606624,86167068,12348648]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr94,fr98,fr154,fr110,fr161,fr13,fr121,fr186,fr173,fr167,fr189,fr191],[4,3781264,12024212,106001556,1207056,1008076,67063568,1008076,22887024,4013167,2479300,954312,394180,22671232,24687384,41811724,5796720]⟩,⟨[fr91,fr1,fr3,fr4,fr46,fr97,fr98,fr184,fr154,fr161,fr13,fr121,fr186,fr183,fr192,fr169,fr175],[2,1890632,603528,343018,22586423,905320,10945361,15346511,25022644,(-3822006),1239650,477156,197090,161020,11852931,21821989,32910486]⟩,⟨[fr91,fr1,fr35,fr3,fr94,fr46,fr98,fr154,fr187,fr110,fr161,fr13,fr121,fr186,fr183,fr192,fr178],[5,4726580,130410318,1508820,857545,75004140,8825320,2870295,13995371,87810664,(-11270105),3099125,1192890,492725,402550,48170410,39114011]⟩,⟨[fr91,fr1,fr21,fr106,fr3,fr31,fr98,fr154,fr185,fr110,fr161,fr13,fr121,fr186,fr33,fr193,fr171],[4,3781264,147320059,6836447,1207056,12343692,3661727,(-1796067),52680475,17278738,(-9463992),2479300,954312,394180,6546972,504038,51746745]⟩,⟨[fr91,fr1,fr3,fr31,fr98,fr154,fr110,fr161,fr13,fr121,fr186,fr33,fr194,fr193,fr173,fr195,fr49],[31,29304796,9354684,95663613,245032384,588689316,1339127890,(-222138243),19214575,7395918,3054895,50739033,400834066,18785525,216450792,29758461,274710268]⟩,⟨[fr91,fr29,fr98,fr154,fr110,fr161,fr193,fr173,fr195,fr58,fr176],[0,2,40,40,80,(-10),1,40,2,(-42),30]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr31,fr98,fr154,fr110,fr161,fr13,fr121,fr186,fr33,fr194,fr173,fr196],[1,945316,3258072,34312978,301764,3085923,16765892,3840361,12898440,(-1105903),619825,238578,98545,1636743,3840361,10012207,252019]⟩,⟨[fr91,fr1,fr2,fr106,fr3,fr31,fr184,fr154,fr110,fr161,fr13,fr121,fr186,fr33,fr197,fr198,fr49],[6,5671896,59370794,3394398,1810584,18515538,34134240,91447752,77664852,(-14195988),3718950,1431468,591270,9820458,29001556,756057,144718048]⟩,⟨[fr91,fr74,fr2,fr185,fr199,fr58,fr176],[0,2,1,1,1,(-3),1]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr31,fr98,fr184,fr154,fr110,fr161,fr13,fr121,fr186,fr33,fr200,fr201],[3,2835948,61301005,526500,905292,9257769,50297676,28845079,79360554,58993946,(-10878279),1859475,715734,295635,4910229,10954968,756057]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr31,fr98,fr184,fr154,fr110,fr161,fr13,fr121,fr186,fr33,fr200,fr201],[3,2835948,61301005,526500,905292,9257769,50297676,28845079,79360554,58993946,(-10878279),1859475,715734,295635,4910229,10954968,756057]⟩,⟨[fr91,fr1,fr92,fr35,fr2,fr3,fr94,fr95,fr98,fr184,fr154,fr185,fr110,fr122,fr202,fr104,fr183],[3,2835948,1859475,30036758,16918224,905292,514527,5366746,27580162,14338389,39370598,4337692,37040794,6762063,715734,295635,241530]⟩,⟨[fr91,fr1,fr92,fr35,fr2,fr21,fr3,fr31,fr154,fr185,fr110,fr122,fr202,fr104,fr33,fr194,fr193],[2,1890632,1239650,22498002,11999828,16506400,603528,6171846,7726424,12509546,25888284,4731996,477156,197090,3273486,5206234,252019]⟩]
private theorem frk12:FQ.allOk 16 frc12=true:=by decide +kernel
private noncomputable def frc13:List FQ.C:=[⟨[fr91,fr1,fr92,fr2,fr3,fr31,fr98,fr184,fr185,fr187,fr110,fr122,fr202,fr104,fr33,fr197,fr198],[12,11343792,7437900,151000567,3621168,37031076,89988141,5040380,41797244,28219652,155329704,28391976,2862936,1182540,19640916,25744133,1512114]⟩,⟨[fr91,fr1,fr92,fr35,fr2,fr3,fr31,fr98,fr184,fr154,fr110,fr122,fr202,fr104,fr33,fr200,fr201],[3,2835948,1859475,61301005,526500,905292,9257769,50297676,28845079,79360554,58993946,10878279,715734,295635,4910229,10954968,756057]⟩,⟨[fr91,fr1,fr92,fr35,fr2,fr3,fr31,fr98,fr184,fr154,fr110,fr122,fr202,fr104,fr33,fr200,fr201],[3,2835948,1859475,61301005,526500,905292,9257769,50297676,28845079,79360554,58993946,10878279,715734,295635,4910229,10954968,756057]⟩,⟨[fr91,fr1,fr92,fr35,fr2,fr3,fr94,fr95,fr98,fr184,fr154,fr185,fr110,fr108,fr203,fr183,fr104],[3,2835948,1859475,30036758,16918224,905292,514527,5366746,27580162,14338389,39370598,4337692,37040794,715734,6762063,241530,295635]⟩,⟨[fr91,fr1,fr92,fr35,fr2,fr21,fr3,fr31,fr154,fr185,fr110,fr108,fr203,fr33,fr194,fr193,fr104],[2,1890632,1239650,22498002,11999828,16506400,603528,6171846,7726424,12509546,25888284,477156,4731996,3273486,5206234,252019,197090]⟩,⟨[fr91,fr1,fr92,fr2,fr3,fr31,fr98,fr184,fr185,fr187,fr110,fr108,fr203,fr33,fr197,fr198,fr104],[12,11343792,7437900,151000567,3621168,37031076,89988141,5040380,41797244,28219652,155329704,2862936,28391976,19640916,25744133,1512114,1182540]⟩,⟨[fr91,fr1,fr92,fr35,fr2,fr3,fr31,fr98,fr184,fr154,fr110,fr108,fr203,fr33,fr200,fr201,fr104],[3,2835948,1859475,61301005,526500,905292,9257769,50297676,28845079,79360554,58993946,715734,10878279,4910229,10954968,756057,295635]⟩,⟨[fr91,fr1,fr92,fr35,fr2,fr3,fr31,fr98,fr184,fr154,fr110,fr108,fr203,fr33,fr200,fr201,fr104],[3,2835948,1859475,61301005,526500,905292,9257769,50297676,28845079,79360554,58993946,715734,10878279,4910229,10954968,756057,295635]⟩,⟨[fr91,fr92,fr35,fr2,fr21,fr3,fr102,fr4,fr5,fr95,fr163,fr154,fr204,fr111,fr26,fr170,fr205],[1,619825,17034088,1445142,2518022,7790392,1124688,252019,1449180,2057282,3181970,(-5239252),(-6206102),(-945316),238578,98545,1047426]⟩,⟨[fr91,fr35,fr2,fr21,fr3,fr102,fr4,fr5,fr6,fr95,fr154,fr204,fr111,fr26,fr170,fr206,fr13],[1,13852118,4627112,5699992,4608422,4306658,252019,1449180,9545910,5239252,(-5239252),(-6206102),(-945316),238578,98545,1047426,619825]⟩,⟨[fr91,fr92,fr35,fr2,fr3,fr4,fr5,fr31,fr95,fr184,fr154,fr185,fr204,fr111,fr26,fr170,fr207],[21,13016325,325221086,183429168,6337044,5292399,1275111,29157669,23764476,34326608,79215348,82079814,110844706,(-19851636),5010138,2069445,23223963]⟩,⟨[fr91,fr92,fr35,fr2,fr21,fr3,fr102,fr4,fr5,fr95,fr163,fr154,fr112,fr113,fr26,fr170,fr208],[3,1859475,51102264,4335426,7554066,23371176,3374064,756057,4347540,6171846,9545910,(-15717756),(-17672990),945316,715734,295635,3142278]⟩,⟨[fr91,fr35,fr2,fr106,fr3,fr102,fr4,fr5,fr95,fr184,fr185,fr112,fr113,fr26,fr170,fr209,fr13],[24,358443884,158813580,28604388,55285170,48042834,6048456,34780320,49374768,25993052,40208826,6127968,7562528,5725872,2365080,(-2520255),14875800]⟩,⟨[fr91,fr92,fr35,fr3,fr5,fr94,fr31,fr95,fr98,fr184,fr154,fr185,fr112,fr113,fr26,fr170,fr210],[6,3718950,89884464,1810584,115203,1512114,8579877,6623774,10934378,16194020,43470400,20759300,49689764,1890632,1431468,591270,9659646]⟩,⟨[fr91,fr92,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr96,fr154,fr185,fr115,fr26,fr170],[1,619825,13852118,7420248,8104294,388834,2513570,2211806,252019,1449180,2057282,325486,(-2446116),3491420,619830,238578,98545]⟩,⟨[fr229,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr46,fr97,fr98,fr123,fr239,fr132,fr124,fr238,fr133],[2,192174528,2115890436,876064430,510083824,434880934,50455288,290117938,674301656,2471569074,657400604,71370272,123798052,756596317,61646244,123798052,756596317]⟩,⟨[fr229,fr1,fr35,fr2,fr21,fr47,fr3,fr102,fr4,fr5,fr23,fr97,fr123,fr136,fr128,fr134,fr235],[60,5765235840,83198731200,27689379636,14853237232,19148821964,15302514720,13046428020,1513658640,8703538140,12545375320,31888142508,12705840588,7923549321,3713941560,1849387320,7923549321]⟩,⟨[fr229,fr1,fr35,fr2,fr3,fr102,fr4,fr5,fr6,fr23,fr143,fr98,fr123,fr150,fr110,fr137,fr235],[3,288261792,3895555898,1087568609,765125736,652321401,75682932,435176907,3152963812,742788312,1403202587,264380662,354651512,185697078,89435979,92469366,185697078]⟩,⟨[fr229,fr35,fr2,fr21,fr47,fr3,fr102,fr4,fr5,fr23,fr96,fr123,fr13,fr150,fr109,fr242,fr235],[60,83198731200,27689379636,14853237232,19148821964,15302514720,13046428020,1513658640,8703538140,12545375320,5765235840,12705840588,1338554199,2375387361,37653378348,1849387320,7923549321]⟩,⟨[fr255,fr1,fr92,fr35,fr21,fr22,fr12,fr4,fr8,fr9,fr256,fr16,fr121,fr186,fr257,fr183],[172,12049471180,7188616504,38997863192,248245067220,37939156116,1720000,3012445152,41997768556,225695485592,8548423560,(-37262045979),2274475540,5294354360,2029306220,1303823468]⟩,⟨[fr255,fr1,fr92,fr21,fr29,fr12,fr258,fr4,fr31,fr32,fr16,fr121,fr186,fr257,fr33,fr259],[4,280220260,167177128,36862283512,39150993104,40000,15672023136,100378340,1128299672,4388998340,(-6925638159),52894780,123124520,1128299672,582513104,16800322808]⟩,⟨[fr255,fr1,fr92,fr35,fr21,fr22,fr12,fr258,fr31,fr9,fr16,fr121,fr186,fr257,fr33,fr260],[84,5884625460,3510719688,22647554932,104935608156,4994708884,840000,10422238430,23694293112,133123463064,(-20622820613),1110790380,2585614920,117487270,12232775184,1053972570]⟩,⟨[fr255,fr1,fr92,fr21,fr12,fr258,fr5,fr6,fr32,fr8,fr9,fr16,fr121,fr186,fr257,fr261],[212,14851673780,8860387784,182340013380,2120000,77809212886,28926688104,111633495576,17991660568,115616630404,143516806200,(-55438174917),2803423340,6525599560,1991567414,2660026010]⟩,⟨[fr255,fr1,fr92,fr21,fr22,fr12,fr37,fr31,fr9,fr16,fr121,fr186,fr257,fr33,fr262,fr263],[84,5884625460,3510719688,62541730816,1116718661,840000,9089109438,23694293112,101386798694,(-20622820613),1110790380,2585614920,117487270,12232775184,15868332185,1053972570]⟩,⟨[fr255,fr1,fr92,fr12,fr258,fr5,fr37,fr31,fr32,fr8,fr9,fr16,fr121,fr186,fr257,fr264],[212,14851673780,8860387784,2120000,208301054886,3862209052,22661789640,25064479052,149989177668,34735403564,67229267800,(-60457091917),2803423340,6525599560,4501025914,2660026010]⟩,⟨[fr255,fr1,fr92,fr12,fr258,fr37,fr31,fr32,fr8,fr9,fr16,fr121,fr186,fr257,fr33,fr265],[212,14851673780,8860387784,2120000,183206469886,42486511790,41877851002,113351083568,17922031614,102361686800,(-57445741717),2803423340,6525599560,2995350814,12951162898,2660026010]⟩,⟨[fr255,fr1,fr92,fr21,fr22,fr12,fr4,fr94,fr95,fr8,fr9,fr24,fr16,fr121,fr186,fr183],[172,12049471180,7188616504,178797764396,33664944336,1720000,983138932,2029306220,8548423560,29175133216,199520257740,43272074972,(-37262045979),2274475540,5294354360,1303823468]⟩,⟨[fr255,fr1,fr92,fr35,fr21,fr29,fr22,fr12,fr95,fr8,fr9,fr16,fr121,fr186,fr266,fr183],[4,280220260,167177128,1456078134,8777792264,1543593844,25177802,40000,501891700,223854742,6481152584,(-1005695753),52894780,123124520,23352288,30321476]⟩,⟨[fr255,fr1,fr92,fr2,fr12,fr258,fr5,fr6,fr46,fr32,fr8,fr16,fr121,fr186,fr266,fr259],[12,840660780,501531384,9985127924,120000,14299205532,1637359704,971771260,224673628,12291554504,3758447832,(-6361877897),158684340,369373560,100378340,15804880632]⟩,⟨[fr255,fr1,fr92,fr35,fr2,fr21,fr22,fr12,fr258,fr31,fr9,fr16,fr121,fr186,fr33,fr260],[4,280220260,167177128,1005724782,234974540,4862662556,249032544,40000,501891700,1128299672,6272076944,(-970849813),52894780,123124520,582513104,50189170]⟩,⟨[fr255,fr1,fr92,fr74,fr2,fr21,fr12,fr258,fr5,fr6,fr8,fr9,fr16,fr121,fr186,fr261],[4,280220260,167177128,752809474,1238757940,2349377444,40000,1505675100,545786568,2256599344,2256599344,2256943344,(-970849813),52894780,123124520,50189170]⟩,⟨[fr255,fr1,fr92,fr21,fr106,fr12,fr37,fr31,fr7,fr9,fr16,fr121,fr186,fr33,fr262,fr263],[4,280220260,167177128,2855208060,56152,40000,264975778,1010840478,234918388,4766457996,(-970849813),52894780,123124520,465053910,752809474,50189170]⟩,⟨[fr255,fr1,fr92,fr22,fr12,fr37,fr31,fr16,fr121,fr186,fr266,fr33,fr264,fr48,fr49,fr68],[3228,226137749820,134911942296,1190834012602,32280000,4114766723294,910537835304,(-1053834741971),42686087460,99361487640,56874572192,470088074928,10663982286,110946360768,5388910301124,5404041876768]⟩,⟨[fr255,fr1,fr92,fr29,fr12,fr258,fr31,fr16,fr121,fr186,fr33,fr264,fr48,fr49,fr69,fr65],[40,2802202600,1671771280,13046007602,400000,55173260880,11282996720,(-11586238740),528947800,1231245200,5825131040,689665761,375548122,53731071718,8772678220,51724651315]⟩,⟨[fr255,fr1,fr92,fr21,fr12,fr31,fr32,fr9,fr16,fr121,fr186,fr266,fr33,fr264,fr48,fr66],[540,37829735100,22568912280,1689993806304,5400000,152320455720,831014412084,880234982520,(-170497814095),7140795300,16621810200,9026397376,78639269040,1692449508,16913015244,1020008397404]⟩,⟨[fr255,fr35,fr29,fr16,fr266,fr264,fr48,fr58,fr176,fr60],[0,10,135,(-20),1,1,5,(-135),65,80]⟩]
private theorem frk13:FQ.allOk 16 frc13=true:=by decide +kernel
private noncomputable def frc14:List FQ.C:=[⟨[fr255,fr1,fr92,fr12,fr258,fr31,fr9,fr16,fr121,fr186,fr266,fr33,fr264,fr272,fr273,fr65],[21000,1471156365000,877679922000,210000000,8790650483730,5923573278000,17528983321500,(-4066471994240),277697595000,646403730000,83640161012,3058193796000,76804029087,122457743790,3900930571950,10634610291005]⟩,⟨[fr255,fr21,fr32,fr16,fr266,fr273,fr66,fr67,fr68],[0,93,93,(-10),1,15,98,3,60]⟩,⟨[fr255,fr1,fr92,fr21,fr12,fr31,fr32,fr9,fr16,fr121,fr186,fr266,fr33,fr264,fr66,fr69],[108,7565947020,4513782456,191795140596,1080000,30464091144,50066844408,161013205176,(-22197811351),1428159060,3324362040,803026720,15727853808,150567510,66880974410,33826030488]⟩,⟨[fr255,fr1,fr92,fr21,fr12,fr258,fr37,fr31,fr32,fr9,fr16,fr121,fr186,fr33,fr265,fr71],[16,1120881040,668708512,346654548,160000,14052967600,5011263776,4513198688,5050803468,11003341404,(-5381074659),211579120,492498080,2330052416,200756680,5990701628]⟩,⟨[fr255,fr1,fr92,fr12,fr5,fr37,fr6,fr8,fr16,fr121,fr186,fr266,fr265,fr72,fr73,fr270],[55740,3904869323100,2329613278680,557400000,7605535825080,23126750249070,61608148173780,46526930016210,(-5301948476905),737088759300,1715740186200,751715846444,694257659944,62770871566520,2244890691320,37322298499420]⟩,⟨[fr255,fr1,fr92,fr12,fr5,fr6,fr32,fr8,fr16,fr121,fr186,fr266,fr72,fr73,fr273,fr68],[412,28862686780,17219244184,4120000,56216016504,121276807248,334097377316,176853269840,(-65106952493),5448162340,12681825560,11466209616,391431317224,24059659828,171993144240,632396114368]⟩,⟨[fr255,fr1,fr92,fr74,fr2,fr12,fr31,fr9,fr16,fr121,fr186,fr266,fr33,fr265,fr72,fr69],[48,3362643120,2006125536,24008288827,9410543316,480000,13539596064,40066247592,(-1852485340),634737360,1477494240,351324190,6990157248,75283755,32164365864,15033791328]⟩,⟨[fr255,fr1,fr92,fr2,fr12,fr5,fr6,fr7,fr8,fr16,fr121,fr186,fr266,fr265,fr72,fr270],[1940,135906826100,81080907080,1294989328350,19400000,264706485480,3094139028150,949901362970,1619344173510,(-108010185355),25653968300,59715392200,6025895164,15302904704,1330889992520,980814901820]⟩,⟨[fr255,fr1,fr92,fr12,fr5,fr6,fr32,fr8,fr16,fr121,fr186,fr266,fr72,fr273,fr67,fr75],[412,28862686780,17219244184,4120000,56216016504,121276807248,334097377316,176853269840,92992076099,5448162340,12681825560,11466209616,1023827431592,171993144240,24059659828,632396114368]⟩,⟨[fr255,fr1,fr92,fr74,fr2,fr12,fr258,fr31,fr8,fr9,fr16,fr121,fr186,fr33,fr273,fr70],[4,280220260,167177128,2178444046,2759358719,40000,1089236061,1050172450,78127222,3260726744,(-468958113),52894780,123124520,504385882,1089236061,100378340]⟩,⟨[fr255,fr1,fr92,fr21,fr22,fr4,fr5,fr94,fr37,fr95,fr8,fr9,fr16,fr121,fr97,fr129],[172,12049471180,7188616504,174983915860,34638560288,467673840,23468822424,3848594780,4256838658,3848594780,42743993726,186394387352,(-27862388419),2274475540,1720000,5294354360]⟩,⟨[fr255,fr1,fr92,fr35,fr21,fr12,fr4,fr79,fr31,fr32,fr256,fr24,fr78,fr202,fr104,fr257],[4,280220260,167177128,40279292776,37990583184,40000,100378340,1165026208,545786568,44668291116,1128299672,14543723464,(-2725557457),52894780,123124520,1128299672]⟩,⟨[fr255,fr1,fr92,fr21,fr22,fr12,fr94,fr95,fr32,fr8,fr9,fr24,fr78,fr202,fr104,fr183],[4,280220260,167177128,3152084916,725746442,40000,70056864,221664244,983138932,644195926,3668298910,2252398762,(-912286601),52894780,123124520,30321476]⟩,⟨[fr255,fr1,fr92,fr21,fr12,fr5,fr6,fr32,fr8,fr9,fr256,fr24,fr78,fr202,fr104,fr266],[12,840660780,501531384,8254779196,120000,1637359704,747097632,3812101680,3758447832,8479452824,1505675100,4314077608,(-2410657739),158684340,369373560,100378340]⟩,⟨[fr255,fr1,fr92,fr35,fr21,fr29,fr12,fr94,fr79,fr83,fr8,fr9,fr256,fr82,fr108,fr104],[4,280220260,167177128,289423247,7294833590,2423409042,40000,32155019,873846856,22741107,827822886,4946743354,32155019,760679221,52894780,123124520]⟩,⟨[fr275,fr276,fr2,fr29,fr93,fr3,fr102,fr13,fr4,fr5,fr86,fr96,fr97,fr98,fr277,fr100,fr278],[1,41794282,1745352277,1251449488,57787711,64414713,64414713,10000,25094585,136446642,564149836,70055065,856314997,160318643,13223695,628564549,30781130]⟩,⟨[fr275,fr276,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr96,fr97,fr98,fr277,fr100,fr103,fr279],[12,501531384,3439083280,3260726744,3260726744,120000,301135020,785657240,851702464,5066393104,840660780,15251280340,1923823716,158684340,10030524776,252563987,369373560]⟩,⟨[fr275,fr105,fr78],[0,1,(-1)]⟩,⟨[fr275,fr105,fr82],[0,1,1]⟩,⟨[fr275,fr105,fr78],[0,1,(-1)]⟩,⟨[fr275,fr105,fr82],[0,1,1]⟩,⟨[fr275,fr16,fr105],[0,(-1),1]⟩,⟨[fr275,fr276,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr96,fr97,fr98,fr16,fr283,fr279,fr100],[12,501531384,3439083280,3260726744,3260726744,120000,301135020,785657240,851702464,5066393104,840660780,15251280340,1923823716,223489033,158684340,369373560,10030524776]⟩,⟨[fr275,fr16,fr78],[0,1,(-1)]⟩,⟨[fr275,fr16,fr82],[0,1,1]⟩,⟨[fr275,fr109,fr110],[0,1,1]⟩,⟨[fr275,fr16,fr105],[0,(-1),1]⟩,⟨[fr275,fr276,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr98,fr16,fr283,fr109,fr100,fr111,fr279],[12,501531384,3439083280,3260726744,3260726744,120000,301135020,785657240,851702464,5066393104,1923823716,223489033,158684340,15251280340,10030524776,(-840660780),369373560]⟩,⟨[fr275,fr16,fr78],[0,1,(-1)]⟩,⟨[fr275,fr16,fr82],[0,1,1]⟩,⟨[fr275,fr16,fr105],[0,(-1),1]⟩,⟨[fr275,fr276,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr98,fr16,fr283,fr100,fr112,fr113,fr279],[12,501531384,3439083280,3260726744,3260726744,120000,301135020,785657240,851702464,5066393104,1923823716,223489033,158684340,10030524776,(-14971060080),280220260,369373560]⟩,⟨[fr275,fr16,fr78],[0,1,(-1)]⟩,⟨[fr275,fr16,fr82],[0,1,1]⟩,⟨[fr275,fr16,fr105],[0,(-1),1]⟩,⟨[fr275,fr276,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr98,fr16,fr283,fr100,fr114,fr115,fr279],[12,501531384,3439083280,3260726744,3260726744,120000,301135020,785657240,851702464,5066393104,1923823716,223489033,158684340,10030524776,14410619560,840660780,369373560]⟩]
private theorem frk14:FQ.allOk 16 frc14=true:=by decide +kernel
private noncomputable def frc15:List FQ.C:=[⟨[fr275,fr16,fr78],[0,1,(-1)]⟩,⟨[fr275,fr16,fr82],[0,1,1]⟩,⟨[fr275,fr109,fr110],[0,1,1]⟩,⟨[fr275,fr16,fr105],[0,(-1),1]⟩,⟨[fr275,fr16,fr78],[0,1,(-1)]⟩,⟨[fr275,fr16,fr82],[0,1,1]⟩,⟨[fr275,fr16,fr105],[0,(-1),1]⟩,⟨[fr275,fr16,fr78],[0,1,(-1)]⟩,⟨[fr275,fr16,fr82],[0,1,1]⟩,⟨[fr275,fr16,fr105],[0,(-1),1]⟩,⟨[fr275,fr16,fr78],[0,1,(-1)]⟩,⟨[fr275,fr16,fr82],[0,1,1]⟩,⟨[fr275,fr17,fr105],[0,1,1]⟩,⟨[fr275,fr17,fr116],[0,1,1]⟩,⟨[fr275,fr2,fr3,fr13,fr4,fr31,fr46,fr96,fr97,fr98,fr233,fr117,fr234,fr17,fr284,fr14,fr279],[2,3050274880,407590843,20000,50189170,272893284,582513104,140110130,336512952,1125977490,407590843,1138141154,397749361,110025805,26447390,83588564,61562260]⟩,⟨[fr275,fr120,fr105],[0,1,1]⟩,⟨[fr275,fr120,fr116],[0,1,1]⟩,⟨[fr275,fr120,fr78],[0,1,1]⟩,⟨[fr275,fr122,fr105],[0,1,1]⟩,⟨[fr275,fr122,fr116],[0,1,1]⟩,⟨[fr275,fr122,fr78],[0,1,1]⟩,⟨[fr275,fr1,fr35,fr2,fr3,fr102,fr13,fr4,fr5,fr6,fr143,fr286,fr149,fr110,fr292,fr296,fr293],[6,420330390,961911858,2505183987,1630363372,1630363372,60000,150567510,818679852,3150517350,3267708183,446978066,1747554205,2825214996,250765692,79342170,184686780]⟩,⟨[fr275,fr78,fr155],[0,(-1),1]⟩,⟨[fr275,fr78,fr156],[0,(-1),1]⟩,⟨[fr275,fr78,fr158],[0,1,(-1)]⟩,⟨[fr275,fr78,fr159],[0,1,(-1)]⟩,⟨[fr275,fr78,fr160],[0,1,(-1)]⟩,⟨[fr275,fr78,fr161],[0,1,(-1)]⟩,⟨[fr275,fr78,fr122],[0,1,1]⟩,⟨[fr275,fr158,fr155],[0,(-1),1]⟩,⟨[fr275,fr158,fr156],[0,(-1),1]⟩,⟨[fr275,fr158,fr78],[0,(-1),1]⟩,⟨[fr275,fr158,fr159],[0,1,(-1)]⟩,⟨[fr275,fr158,fr160],[0,1,(-1)]⟩,⟨[fr275,fr158,fr161],[0,1,(-1)]⟩,⟨[fr275,fr158,fr122],[0,1,1]⟩]
private theorem frk15:FQ.allOk 16 frc15=true:=by decide +kernel
private noncomputable def frc16:List FQ.C:=[⟨[fr275,fr159,fr155],[0,(-1),1]⟩,⟨[fr275,fr159,fr156],[0,(-1),1]⟩,⟨[fr275,fr159,fr78],[0,(-1),1]⟩,⟨[fr275,fr159,fr158],[0,(-1),1]⟩,⟨[fr275,fr159,fr160],[0,1,(-1)]⟩,⟨[fr275,fr159,fr161],[0,1,(-1)]⟩,⟨[fr275,fr159,fr122],[0,1,1]⟩,⟨[fr275,fr160,fr155],[0,(-1),1]⟩,⟨[fr275,fr160,fr156],[0,(-1),1]⟩,⟨[fr275,fr160,fr78],[0,(-1),1]⟩,⟨[fr275,fr160,fr158],[0,(-1),1]⟩,⟨[fr275,fr160,fr159],[0,(-1),1]⟩,⟨[fr275,fr1,fr276,fr2,fr3,fr102,fr13,fr4,fr5,fr110,fr160,fr129,fr291,fr174,fr49,fr167,fr175],[12,840660780,501531384,11545784340,3260726744,3260726744,120000,301135020,1637359704,5650429992,223489033,158684340,369373560,11954348492,6990216820,6769798032,1923823716]⟩,⟨[fr275,fr1,fr276,fr35,fr2,fr3,fr102,fr13,fr4,fr5,fr110,fr160,fr129,fr291,fr49,fr167,fr178],[12,840660780,501531384,11954348492,11545784340,3260726744,3260726744,120000,301135020,1637359704,5650429992,223489033,158684340,369373560,6990216820,6769798032,10030524776]⟩,⟨[fr275,fr160,fr161],[0,1,(-1)]⟩,⟨[fr275,fr160,fr122],[0,1,1]⟩,⟨[fr275,fr161,fr155],[0,(-1),1]⟩,⟨[fr275,fr161,fr156],[0,(-1),1]⟩,⟨[fr275,fr161,fr78],[0,(-1),1]⟩,⟨[fr275,fr161,fr158],[0,(-1),1]⟩,⟨[fr275,fr161,fr159],[0,(-1),1]⟩,⟨[fr275,fr161,fr160],[0,(-1),1]⟩,⟨[fr275,fr168,fr33],[0,1,1]⟩,⟨[fr275,fr33,fr168],[0,1,1]⟩,⟨[fr275,fr161,fr122],[0,1,1]⟩,⟨[fr275,fr122,fr155],[0,1,1]⟩,⟨[fr275,fr122,fr156],[0,1,1]⟩,⟨[fr275,fr122,fr78],[0,1,1]⟩,⟨[fr275,fr122,fr158],[0,1,1]⟩,⟨[fr275,fr122,fr159],[0,1,1]⟩,⟨[fr275,fr122,fr160],[0,1,1]⟩,⟨[fr275,fr122,fr161],[0,1,1]⟩,⟨[fr275,fr203,fr155],[0,1,1]⟩,⟨[fr275,fr203,fr156],[0,1,1]⟩,⟨[fr275,fr203,fr78],[0,1,1]⟩,⟨[fr275,fr203,fr158],[0,1,1]⟩]
private theorem frk16:FQ.allOk 16 frc16=true:=by decide +kernel
private noncomputable def frc17:List FQ.C:=[⟨[fr275,fr203,fr159],[0,1,1]⟩,⟨[fr275,fr203,fr160],[0,1,1]⟩,⟨[fr275,fr203,fr161],[0,1,1]⟩,⟨[fr275,fr203,fr155],[0,1,1]⟩,⟨[fr275,fr203,fr156],[0,1,1]⟩,⟨[fr275,fr203,fr78],[0,1,1]⟩,⟨[fr275,fr203,fr158],[0,1,1]⟩,⟨[fr275,fr203,fr159],[0,1,1]⟩,⟨[fr275,fr203,fr160],[0,1,1]⟩,⟨[fr275,fr203,fr161],[0,1,1]⟩,⟨[fr275,fr203,fr155],[0,1,1]⟩,⟨[fr275,fr203,fr156],[0,1,1]⟩,⟨[fr275,fr203,fr78],[0,1,1]⟩,⟨[fr275,fr203,fr158],[0,1,1]⟩,⟨[fr275,fr203,fr159],[0,1,1]⟩,⟨[fr275,fr203,fr160],[0,1,1]⟩,⟨[fr275,fr203,fr161],[0,1,1]⟩,⟨[fr275,fr203,fr155],[0,1,1]⟩,⟨[fr275,fr203,fr156],[0,1,1]⟩,⟨[fr275,fr203,fr78],[0,1,1]⟩,⟨[fr275,fr203,fr158],[0,1,1]⟩,⟨[fr275,fr203,fr159],[0,1,1]⟩,⟨[fr275,fr203,fr160],[0,1,1]⟩,⟨[fr275,fr203,fr161],[0,1,1]⟩,⟨[fr275,fr203,fr155],[0,1,1]⟩,⟨[fr275,fr203,fr156],[0,1,1]⟩,⟨[fr275,fr203,fr78],[0,1,1]⟩,⟨[fr275,fr203,fr158],[0,1,1]⟩,⟨[fr275,fr203,fr159],[0,1,1]⟩,⟨[fr275,fr203,fr160],[0,1,1]⟩,⟨[fr275,fr203,fr161],[0,1,1]⟩]
private theorem frk17:FQ.allOk 16 frc17=true:=by decide +kernel
private noncomputable def frc18:List FQ.C:=[⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr13,fr124,fr125,fr126,fr127],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr126,fr124,fr125,fr128,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,1309813,238578,1309813,619825,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr126,fr124,fr125,fr128,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,1309813,238578,1309813,619825,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr126,fr124,fr125,fr130,fr131],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,1309813,238578,1309813,619825,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr3,fr102,fr4,fr5,fr6,fr95,fr97,fr123,fr126,fr124,fr125,fr128,fr129],[1,945316,13852118,4627112,5699992,2513570,2211806,252019,1449180,9545910,5239252,5260786,2094852,1309813,238578,1309813,619825,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr126,fr124,fr125,fr128,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,1309813,238578,1309813,619825,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr126,fr124,fr125,fr130,fr131],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,1309813,238578,1309813,619825,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr128,fr134,fr125,fr126,fr127],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr128,fr134,fr125,fr135,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr135,fr128,fr134,fr125,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,1309813,619825,238578,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr135,fr134,fr125,fr130,fr131],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,1309813,238578,1309813,619825,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr3,fr102,fr4,fr5,fr6,fr95,fr97,fr123,fr128,fr134,fr125,fr126,fr127],[1,945316,13852118,4627112,5699992,2513570,2211806,252019,1449180,9545910,5239252,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr135,fr128,fr134,fr125,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,1309813,619825,238578,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr135,fr134,fr125,fr130,fr131],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,1309813,238578,1309813,619825,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr128,fr137,fr125,fr126,fr127],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr128,fr137,fr125,fr135,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr128,fr137,fr125,fr138,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr138,fr137,fr125,fr130,fr131],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,1309813,238578,1309813,619825,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr128,fr137,fr125,fr126,fr127],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr128,fr137,fr125,fr135,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr128,fr137,fr125,fr138,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr138,fr128,fr137,fr125,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,1309813,619825,238578,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr138,fr137,fr125,fr130,fr131],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,1309813,238578,1309813,619825,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr130,fr137,fr125,fr126,fr127],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr130,fr137,fr125,fr135,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr130,fr137,fr125,fr138,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr5,fr6,fr95,fr143,fr98,fr123,fr139,fr110,fr137,fr125,fr131],[1,945316,13112222,3527040,2513570,2211806,252019,1449180,10465894,2479300,4599920,739896,1174868,619825,259118,238578,619825,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr130,fr137,fr125,fr126,fr127],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr130,fr137,fr125,fr135,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr97,fr123,fr130,fr137,fr125,fr138,fr129],[1,945316,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,5260786,2094852,619825,238578,1309813,1309813,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr5,fr6,fr95,fr143,fr98,fr123,fr139,fr110,fr137,fr125,fr131],[1,945316,13112222,3527040,2513570,2211806,252019,1449180,10465894,2479300,4599920,739896,1174868,619825,259118,238578,619825,98545]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr5,fr6,fr95,fr143,fr98,fr123,fr139,fr110,fr137,fr125,fr131],[1,945316,13112222,3527040,2513570,2211806,252019,1449180,10465894,2479300,4599920,739896,1174868,619825,259118,238578,619825,98545]⟩,⟨[fr91,fr35,fr2,fr3,fr102,fr4,fr5,fr143,fr96,fr98,fr123,fr149,fr150,fr109,fr151,fr152,fr133,fr148],[3,37466760,15235023,7540710,6635418,756057,4347540,9257769,2835948,4089594,1045304,7742597,1859475,5574582,295635,715734,2450745,2147202]⟩,⟨[fr229,fr1,fr35,fr2,fr21,fr47,fr3,fr102,fr4,fr5,fr23,fr97,fr123,fr150,fr126,fr124,fr235,fr236],[60,5765235840,83198731200,27689379636,14853237232,19148821964,15302514720,13046428020,1513658640,8703538140,12545375320,31888142508,12705840588,3713941560,4209607761,1849387320,3713941560,4209607761]⟩,⟨[fr229,fr1,fr35,fr2,fr21,fr47,fr3,fr102,fr4,fr5,fr23,fr97,fr123,fr150,fr126,fr124,fr133,fr236],[60,5765235840,83198731200,24718226388,8910930736,14692092092,15302514720,13046428020,1513658640,8703538140,12545375320,37830449004,11220263964,3713941560,6809366853,1849387320,3713941560,6809366853]⟩,⟨[fr229,fr35,fr2,fr47,fr243,fr3,fr102,fr4,fr5,fr23,fr96,fr123,fr149,fr150,fr109,fr152,fr235,fr148],[15,20799682800,8357871690,577597730,658436287,2508756106,1944734431,378414660,2175884535,3136343830,1441308960,1773257560,3583495668,928485390,6542291025,462346830,928485390,1387040490]⟩]
private theorem frk18:FQ.allOk 17 frc18=true:=by decide +kernel
private noncomputable def frc19:List FQ.C:=[⟨[fr229,fr35,fr2,fr21,fr47,fr3,fr102,fr4,fr5,fr23,fr96,fr123,fr150,fr139,fr109,fr152,fr133,fr236],[42,58239111840,18311722386,8255579344,11797910336,10711760304,9132499614,1059561048,6092476698,8781762724,4035665088,8358666732,1338554199,1261204893,28499051562,1294571124,1338554199,5144918265]⟩,⟨[fr255,fr1,fr92,fr2,fr22,fr12,fr5,fr6,fr7,fr267,fr8,fr9,fr16,fr121,fr186,fr264,fr268],[4,280220260,167177128,2824501644,4266107526,40000,545786568,5849853696,1927498196,4015133600,3089477422,249376544,(-970849813),52894780,123124520,50189170,4015133600]⟩,⟨[fr255,fr1,fr92,fr2,fr12,fr5,fr269,fr37,fr6,fr8,fr9,fr16,fr121,fr186,fr264,fr270,fr271],[4,280220260,167177128,485892314,40000,545786568,2133053763,1927498196,3922355500,3089477422,249376544,(-970849813),52894780,123124520,50189170,4015133600,2133053763]⟩,⟨[fr275,fr276,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr96,fr97,fr105,fr277,fr282,fr278],[60,2507656920,9619118580,27637347372,16454011724,18808577608,26334158496,26334158496,600000,1505675100,8186798520,11282996720,4203303900,36134302596,1905574653,793421700,30091574328,1846867800]⟩,⟨[fr275,fr276,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr96,fr97,fr105,fr277,fr282,fr279],[60,2507656920,9619118580,27637347372,16454011724,18808577608,26334158496,26334158496,600000,1505675100,8186798520,11282996720,4203303900,36134302596,3752442453,793421700,30091574328,1846867800]⟩,⟨[fr275,fr276,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr96,fr97,fr16,fr283,fr279,fr282],[60,2507656920,9619118580,27637347372,16454011724,18808577608,26334158496,26334158496,600000,1505675100,8186798520,11282996720,4203303900,36134302596,6132707553,793421700,1846867800,30091574328]⟩,⟨[fr275,fr276,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr16,fr283,fr109,fr282,fr111,fr279],[60,2507656920,9619118580,27637347372,16454011724,18808577608,26334158496,26334158496,600000,1505675100,8186798520,11282996720,6132707553,793421700,36134302596,30091574328,(-4203303900),1846867800]⟩,⟨[fr275,fr276,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr16,fr283,fr282,fr112,fr113,fr279],[60,2507656920,9619118580,27637347372,16454011724,18808577608,26334158496,26334158496,600000,1505675100,8186798520,11282996720,6132707553,793421700,30091574328,(-34733201296),1401101300,1846867800]⟩,⟨[fr275,fr276,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr16,fr283,fr282,fr114,fr115,fr279],[60,2507656920,9619118580,27637347372,16454011724,18808577608,26334158496,26334158496,600000,1505675100,8186798520,11282996720,6132707553,793421700,30091574328,31930998696,4203303900,1846867800]⟩,⟨[fr275,fr276,fr2,fr13,fr5,fr285,fr6,fr46,fr281,fr96,fr98,fr117,fr234,fr119,fr284,fr82,fr279],[4,167177128,4991075476,40000,545786568,100378340,3628382776,5583847100,100378340,280220260,993482492,1603256404,251829580,4465266824,52894780,828399133,123124520]⟩,⟨[fr275,fr276,fr2,fr29,fr13,fr5,fr285,fr46,fr281,fr96,fr98,fr117,fr234,fr119,fr120,fr127,fr279],[4,167177128,8619458252,3628382776,40000,545786568,100378340,1955464324,100378340,280220260,993482492,1603256404,251829580,4465266824,669714793,52894780,123124520]⟩,⟨[fr275,fr276,fr2,fr29,fr13,fr5,fr285,fr46,fr281,fr96,fr98,fr117,fr234,fr119,fr122,fr283,fr279],[4,167177128,8619458252,3628382776,40000,545786568,100378340,1955464324,100378340,280220260,993482492,1603256404,251829580,4465266824,669714793,52894780,123124520]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr14,fr126,fr287,fr148,fr290],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,1253815597,39671085,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr126,fr287,fr148,fr134,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,1253815597,39671085,1253815597,125382846,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr126,fr287,fr148,fr134,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,1253815597,39671085,1253815597,125382846,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr126,fr287,fr148,fr292,fr293],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,1253815597,39671085,1253815597,125382846,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr14,fr287,fr148,fr126,fr290],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr14,fr287,fr148,fr126,fr290],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr126,fr287,fr148,fr134,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,1253815597,39671085,1253815597,125382846,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr126,fr287,fr148,fr134,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,1253815597,39671085,1253815597,125382846,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr126,fr287,fr148,fr292,fr293],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,1253815597,39671085,1253815597,125382846,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr135,fr134,fr294,fr148,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,1253815597,125382846,39671085,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr135,fr134,fr294,fr148,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,1253815597,125382846,39671085,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr135,fr294,fr148,fr292,fr293],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,1253815597,39671085,1253815597,125382846,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr134,fr294,fr148,fr126,fr290],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr134,fr294,fr148,fr135,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr134,fr294,fr148,fr126,fr290],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr134,fr294,fr148,fr135,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr135,fr134,fr294,fr148,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,1253815597,125382846,39671085,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr135,fr294,fr148,fr292,fr293],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,1253815597,39671085,1253815597,125382846,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr138,fr296,fr148,fr292,fr293],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,1253815597,39671085,1253815597,125382846,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr134,fr296,fr148,fr126,fr290],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr134,fr296,fr148,fr135,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr134,fr296,fr148,fr126,fr290],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr134,fr296,fr148,fr135,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr134,fr296,fr148,fr138,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩]
private theorem frk19:FQ.allOk 17 frc19=true:=by decide +kernel
private noncomputable def frc20:List FQ.C:=[⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr138,fr296,fr148,fr292,fr293],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,1253815597,39671085,1253815597,125382846,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr292,fr296,fr148,fr126,fr290],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr292,fr296,fr148,fr135,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr292,fr296,fr148,fr138,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr292,fr296,fr148,fr126,fr290],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr292,fr296,fr148,fr135,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr1,fr2,fr3,fr102,fr13,fr4,fr5,fr31,fr46,fr97,fr98,fr286,fr292,fr296,fr148,fr138,fr291],[3,210165195,859770820,815181686,815181686,30000,75283755,196414310,212925616,1266598276,3602654890,480955929,223489033,125382846,39671085,1253815597,1253815597,92343390]⟩,⟨[fr275,fr21,fr29,fr280,fr3,fr102,fr97,fr153,fr306,fr155],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr275,fr21,fr29,fr280,fr3,fr102,fr97,fr153,fr306,fr156],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr275,fr1,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr98,fr153,fr306,fr78,fr14,fr307,fr279],[12,840660780,15149683648,5003597720,7750596096,7750596096,120000,301135020,1637359704,2256599344,8869964136,1923823716,6209410992,(-7260197064),2468423709,501531384,158684340,369373560]⟩,⟨[fr275,fr21,fr29,fr280,fr3,fr102,fr97,fr306,fr158,fr162],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr275,fr1,fr276,fr2,fr280,fr3,fr13,fr4,fr5,fr97,fr308,fr306,fr158,fr104,fr290,fr164,fr165,fr167],[8,560440520,334354256,863227184,156254444,6677707932,80000,200756680,1091573136,3223263492,3338853966,(-3495108410),731510757,105789560,246249040,4621403110,5483238944,4513198688]⟩,⟨[fr275,fr74,fr21,fr29,fr3,fr102,fr97,fr306,fr158,fr164,fr309],[0,10,14,6,2,2,12,(-6),1,10,6]⟩,⟨[fr275,fr1,fr276,fr35,fr2,fr3,fr102,fr13,fr4,fr31,fr281,fr98,fr306,fr110,fr158,fr104,fr290,fr166],[36,2521982340,1504594152,17222447432,43957741400,10947206440,10947206440,360000,903405060,4912079112,3495078624,12815467004,(-3495078624),9961132728,1252980203,476053020,1108120680,24266443288]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr308,fr306,fr159,fr14,fr186,fr310],[60,4203303900,28427696188,8828769764,16454011724,45142736104,7525580888,600000,1505675100,8186798520,11282996720,31930998696,18808577608,(-30091574328),6132707553,2507656920,793421700,1846867800]⟩,⟨[fr275,fr74,fr21,fr29,fr280,fr3,fr102,fr97,fr306,fr160,fr171],[0,10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr275,fr21,fr280,fr3,fr102,fr97,fr98,fr306,fr160,fr172,fr173],[0,14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fr275,fr1,fr276,fr35,fr2,fr21,fr3,fr102,fr13,fr4,fr79,fr97,fr306,fr160,fr129,fr291,fr168,fr309],[20,1401101300,835885640,3206372860,9212449124,1723671668,8778052832,8778052832,200000,501891700,11282996720,10643666232,(-10030524776),2044235851,264473900,615622600,2728932840,10030524776]⟩,⟨[fr275,fr1,fr276,fr2,fr3,fr102,fr13,fr4,fr5,fr97,fr98,fr306,fr160,fr129,fr291,fr58,fr311,fr167],[20,1401101300,835885640,12418821984,8778052832,8778052832,200000,501891700,2728932840,10643666232,3206372860,(-10030524776),2044235851,264473900,615622600,(-4930044528),(-10030524776),11282996720]⟩,⟨[fr275,fr1,fr74,fr21,fr280,fr13,fr4,fr281,fr97,fr306,fr185,fr161,fr14,fr127,fr312,fr313,fr171],[12,840660780,26174646564,67232119076,4589356216,120000,210170592,1953384584,6525407328,(-6087918660),21327964572,(-2316518619),501531384,158684340,369373560,90964428,28553292420]⟩,⟨[fr275,fr1,fr21,fr13,fr4,fr98,fr306,fr187,fr110,fr161,fr14,fr127,fr312,fr313,fr173,fr167,fr188],[8,560440520,21703881388,80000,140113728,35059297252,303214760,9855588060,43795735088,(-11399626859),334354256,105789560,246249040,60642952,13762357228,3906769168,39421124452]⟩,⟨[fr275,fr1,fr35,fr2,fr13,fr306,fr110,fr161,fr14,fr127,fr312,fr313,fr49,fr173,fr167,fr189,fr190],[1,70055065,598995554,1777330381,10000,125472925,721815016,180660587,41794282,13223695,30781130,25094585,1669426983,313203986,313203986,2195383861,315255888]⟩,⟨[fr275,fr1,fr35,fr2,fr13,fr285,fr306,fr110,fr161,fr14,fr127,fr312,fr49,fr173,fr167,fr189,fr191],[1,70055065,699373894,999398246,10000,25094585,25094585,521058336,105376832,41794282,13223695,30781130,1669426983,513960666,564149836,1091222121,136446642]⟩,⟨[fr275,fr1,fr13,fr79,fr98,fr314,fr306,fr110,fr161,fr14,fr127,fr312,fr313,fr49,fr309,fr175,fr315],[8,560440520,80000,2505631888,6082637923,6767093657,18566854288,13832287276,(-2945483026),334354256,105789560,246249040,200756680,7272777941,2738210083,2970788278,2522047104]⟩,⟨[fr275,fr1,fr13,fr285,fr79,fr314,fr187,fr110,fr161,fr14,fr127,fr312,fr313,fr49,fr309,fr175,fr316],[100,7005506500,1000000,1751421600,48834614600,28926498936,29603488360,49794874296,(-22807165025),4179428200,1322369500,3078113000,758036900,166942698300,92321102908,109706946056,111357970108]⟩,⟨[fr275,fr1,fr13,fr4,fr79,fr98,fr314,fr306,fr110,fr161,fr14,fr127,fr312,fr49,fr173,fr317,fr318],[12,840660780,120000,301135020,6769798032,11954348492,3260726744,9782180232,12171883480,(-1406874339),501531384,158684340,369373560,8078775304,6769798032,1637359704,23500132832]⟩,⟨[fr275,fr1,fr35,fr13,fr285,fr79,fr98,fr306,fr187,fr110,fr161,fr14,fr127,fr312,fr313,fr49,fr178],[20,1401101300,26670775204,200000,350284320,9766922920,3807373440,1108321220,5699033428,34430159472,(-4561433005),835885640,264473900,615622600,151607380,29581166220,14765387708]⟩,⟨[fr275,fr74,fr21,fr29,fr306,fr110,fr161,fr319,fr320,fr171,fr321],[0,20,42,42,25,50,(-10),15,1,5,2]⟩,⟨[fr275,fr1,fr74,fr21,fr280,fr13,fr31,fr97,fr314,fr185,fr161,fr14,fr127,fr312,fr33,fr171,fr322],[12,840660780,20331532384,19095597132,11545784340,120000,3384899016,9743949128,3848594780,9782180232,(-1406874339),501531384,158684340,369373560,1747539312,26103950880,301135020]⟩,⟨[fr275,fr1,fr35,fr2,fr13,fr31,fr306,fr110,fr161,fr14,fr127,fr312,fr33,fr319,fr320,fr173,fr49],[4,280220260,1894090516,5001376384,40000,1128299672,2885092622,7653661908,(-970849813),167177128,52894780,123124520,582513104,2383200922,50189170,3636016866,6677707932]⟩,⟨[fr275,fr1,fr2,fr13,fr5,fr98,fr306,fr110,fr161,fr14,fr127,fr312,fr320,fr173,fr58,fr311,fr167],[4,280220260,16428270588,40000,545786568,11426894204,5268293544,12420063752,(-970849813),167177128,52894780,123124520,50189170,10785619632,(-4749186272),4766401844,2256599344]⟩,⟨[fr275,fr74,fr280,fr97,fr314,fr197,fr49,fr171],[0,19,6,8,2,3,3,12]⟩,⟨[fr275,fr2,fr306,fr110,fr197,fr323,fr49,fr173,fr324],[0,8,3,6,1,3,4,9,6]⟩,⟨[fr275,fr1,fr2,fr13,fr31,fr306,fr110,fr161,fr14,fr127,fr312,fr33,fr197,fr49,fr325,fr326,fr327],[12,840660780,9096265208,120000,3384899016,5019261000,15688951992,(-2912549439),501531384,158684340,369373560,1747539312,7831687660,17079191824,7272033732,10785619632,150567510]⟩,⟨[fr275,fr1,fr2,fr13,fr31,fr314,fr306,fr110,fr161,fr14,fr127,fr312,fr33,fr197,fr49,fr173,fr328],[4,280220260,995461116,40000,1128299672,2257989548,6272076944,5395672360,(-970849813),167177128,52894780,123124520,582513104,380243288,8061734620,249032544,50189170]⟩,⟨[fr275,fr74,fr2,fr185,fr323,fr58,fr311],[0,2,1,1,1,(-3),1]⟩]
private theorem frk20:FQ.allOk 17 frc20=true:=by decide +kernel
private noncomputable def frc21:List FQ.C:=[⟨[fr275,fr1,fr35,fr2,fr13,fr31,fr98,fr314,fr306,fr110,fr161,fr14,fr127,fr312,fr33,fr329,fr330],[12,840660780,8981715884,1175750952,120000,3384899016,20033123796,11287167332,31608729264,23719219192,(-4418224539),501531384,158684340,369373560,1747539312,3758447832,301135020]⟩,⟨[fr275,fr1,fr35,fr2,fr13,fr31,fr98,fr314,fr306,fr110,fr161,fr14,fr127,fr312,fr33,fr329,fr330],[12,840660780,8981715884,1175750952,120000,3384899016,20033123796,11287167332,31608729264,23719219192,(-4418224539),501531384,158684340,369373560,1747539312,3758447832,301135020]⟩,⟨[fr275,fr1,fr276,fr2,fr13,fr285,fr46,fr281,fr98,fr314,fr306,fr185,fr110,fr122,fr331,fr279,fr313],[108,7565947020,4513782456,37711394604,1080000,1891535328,10558806024,14060859248,72332070428,49032722396,139022242528,20836594616,132767465400,24631738227,1428159060,3324362040,818679852]⟩,⟨[fr275,fr1,fr276,fr2,fr21,fr13,fr31,fr314,fr306,fr185,fr110,fr122,fr331,fr279,fr33,fr319,fr320],[4,280220260,167177128,2047444412,1958495588,40000,1128299672,264960364,2203007728,2159050880,5229650664,970849813,52894780,123124520,582513104,906234936,50189170]⟩,⟨[fr275,fr1,fr276,fr2,fr13,fr5,fr31,fr46,fr98,fr306,fr185,fr187,fr110,fr122,fr331,fr279,fr332],[4,280220260,167177128,1043661012,40000,180845538,364941030,1526717284,808686472,(-501891700),1336521894,1087489350,5229650664,970849813,52894780,123124520,50189170]⟩,⟨[fr275,fr1,fr276,fr35,fr2,fr13,fr31,fr98,fr314,fr306,fr110,fr122,fr331,fr279,fr33,fr329,fr330],[12,840660780,501531384,8981715884,1175750952,120000,3384899016,20033123796,11287167332,31608729264,23719219192,4418224539,158684340,369373560,1747539312,3758447832,301135020]⟩,⟨[fr275,fr1,fr276,fr35,fr2,fr13,fr31,fr98,fr314,fr306,fr110,fr122,fr331,fr279,fr33,fr329,fr330],[12,840660780,501531384,8981715884,1175750952,120000,3384899016,20033123796,11287167332,31608729264,23719219192,4418224539,158684340,369373560,1747539312,3758447832,301135020]⟩,⟨[fr275,fr1,fr276,fr2,fr13,fr285,fr46,fr281,fr98,fr314,fr306,fr185,fr110,fr283,fr203,fr313,fr279],[108,7565947020,4513782456,37711394604,1080000,1891535328,10558806024,14060859248,72332070428,49032722396,139022242528,20836594616,132767465400,1428159060,24631738227,818679852,3324362040]⟩,⟨[fr275,fr1,fr276,fr2,fr21,fr13,fr31,fr314,fr306,fr185,fr110,fr283,fr203,fr33,fr319,fr320,fr279],[4,280220260,167177128,2047444412,1958495588,40000,1128299672,264960364,2203007728,2159050880,5229650664,52894780,970849813,582513104,906234936,50189170,123124520]⟩,⟨[fr275,fr1,fr276,fr2,fr280,fr13,fr31,fr314,fr306,fr110,fr283,fr203,fr33,fr197,fr332,fr49,fr279],[12,840660780,501531384,2197780292,373548816,120000,3384899016,6898484916,18816230832,15688951992,158684340,2912549439,1747539312,933202744,150567510,23977676740,369373560]⟩,⟨[fr275,fr74,fr2,fr185,fr323,fr58,fr311],[0,2,1,1,1,(-3),1]⟩,⟨[fr275,fr1,fr276,fr35,fr2,fr13,fr31,fr98,fr314,fr306,fr110,fr283,fr203,fr33,fr329,fr330,fr279],[12,840660780,501531384,8981715884,1175750952,120000,3384899016,20033123796,11287167332,31608729264,23719219192,158684340,4418224539,1747539312,3758447832,301135020,369373560]⟩,⟨[fr275,fr1,fr276,fr35,fr2,fr13,fr31,fr98,fr314,fr306,fr110,fr283,fr203,fr33,fr329,fr330,fr279],[12,840660780,501531384,8981715884,1175750952,120000,3384899016,20033123796,11287167332,31608729264,23719219192,158684340,4418224539,1747539312,3758447832,301135020,369373560]⟩,⟨[fr275,fr276,fr35,fr2,fr21,fr3,fr102,fr13,fr4,fr5,fr281,fr308,fr306,fr204,fr111,fr186,fr310,fr205],[60,2507656920,28427696188,8828769764,16454011724,45142736104,7525580888,600000,1505675100,8186798520,11282996720,18808577608,(-30091574328),(-36134302596),(-4203303900),793421700,1846867800,6132707553]⟩,⟨[fr275,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr306,fr204,fr111,fr186,fr310,fr206,fr14],[60,9619118580,27637347372,16454011724,18808577608,26334158496,26334158496,600000,1505675100,8186798520,11282996720,(-30091574328),(-36134302596),(-4203303900),793421700,1846867800,6132707553,2507656920]⟩,⟨[fr275,fr276,fr35,fr2,fr13,fr4,fr31,fr281,fr98,fr314,fr306,fr185,fr204,fr111,fr186,fr310,fr207],[12,501531384,2983862200,11489873256,120000,301135020,1637359704,1165026208,1109115124,2169153608,5342434616,4439745616,6818024012,(-840660780),158684340,369373560,1406874339]⟩,⟨[fr275,fr276,fr35,fr2,fr21,fr3,fr102,fr13,fr4,fr5,fr281,fr308,fr306,fr112,fr113,fr186,fr310,fr208],[60,2507656920,28427696188,8828769764,16454011724,45142736104,7525580888,600000,1505675100,8186798520,11282996720,18808577608,(-30091574328),(-34733201296),1401101300,793421700,1846867800,6132707553]⟩,⟨[fr275,fr35,fr2,fr3,fr102,fr13,fr4,fr5,fr6,fr281,fr314,fr185,fr112,fr113,fr186,fr310,fr209,fr14],[12,3376138464,7188840096,2931567672,2931567672,120000,301135020,1637359704,6301034700,4356944244,1452314748,987477216,(-719269520),280220260,158684340,369373560,58909497,501531384]⟩,⟨[fr275,fr276,fr35,fr2,fr13,fr285,fr31,fr281,fr98,fr314,fr306,fr185,fr112,fr113,fr186,fr310,fr210],[12,501531384,2180835480,1251282576,120000,301135020,1637359704,1165026208,3518195284,3474072028,9558324896,3837475576,10310351152,280220260,158684340,369373560,2009144379]⟩,⟨[fr275,fr276,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr96,fr306,fr185,fr115,fr186,fr310],[6,250765692,961911858,4399123418,4916178534,245469080,1406874339,1406874339,60000,150567510,818679852,1128299672,77677492,(-1373768752),2044235851,342652898,79342170,184686780]⟩]
private theorem frk21:FQ.allOk 17 frc21=true:=by decide +kernel
private noncomputable def frc22:List FQ.C:=[⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr95,fr97,fr98,fr123,fr139,fr140,fr137,fr125,fr141,fr130,fr131],[6,5671896,59239400,35043620,15081420,13270836,1512114,8695080,6546972,64749436,23873308,4272932,1636743,20740450,1431468,1636743,20740450,2082207,591270]⟩,⟨[fr91,fr1,fr35,fr2,fr3,fr102,fr4,fr31,fr95,fr97,fr98,fr123,fr139,fr130,fr137,fr141,fr125,fr140,fr129],[6,5671896,59239400,35043620,15081420,13270836,1512114,8695080,6546972,64749436,23873308,4272932,1636743,2082207,1431468,20740450,1636743,20740450,591270]⟩,⟨[fr91,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr96,fr123,fr13,fr139,fr109,fr144,fr145,fr125,fr146],[1,13852118,4627112,2518022,3181970,2513570,2211806,252019,1449180,2057282,945316,2094852,222836,396989,6206102,98545,238578,594079,715734]⟩,⟨[fr91,fr35,fr2,fr106,fr3,fr102,fr4,fr5,fr6,fr95,fr143,fr96,fr123,fr139,fr109,fr144,fr145,fr125,fr141],[3,41556354,9938152,3298832,7540710,6635418,756057,4347540,12124018,6504148,5563556,2835948,4312964,1859475,15377562,295635,715734,2450745,2147202]⟩,⟨[fr91,fr35,fr2,fr21,fr106,fr3,fr102,fr4,fr5,fr95,fr96,fr123,fr139,fr147,fr109,fr144,fr145,fr148,fr146],[7,96964826,30607096,14060778,19599758,17594990,15482642,1764133,10144260,14400974,6617212,13772620,848730,3490045,47008090,689815,1670046,2228360,8500183]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr14,fr287,fr288,fr289,fr290],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr289,fr287,fr288,fr134,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,3761446791,396710850,3761446791,1253828460,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr289,fr287,fr288,fr134,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,3761446791,396710850,3761446791,1253828460,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr289,fr287,fr288,fr292,fr293],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,3761446791,396710850,3761446791,1253828460,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr289,fr287,fr288,fr134,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,3761446791,396710850,3761446791,1253828460,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr289,fr287,fr288,fr134,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,3761446791,396710850,3761446791,1253828460,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr289,fr287,fr288,fr292,fr293],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,3761446791,396710850,3761446791,1253828460,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr134,fr294,fr288,fr289,fr290],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr134,fr294,fr288,fr295,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr295,fr134,fr294,fr288,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,3761446791,1253828460,396710850,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr295,fr294,fr288,fr292,fr293],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,3761446791,396710850,3761446791,1253828460,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr134,fr294,fr288,fr289,fr290],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr295,fr134,fr294,fr288,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,3761446791,1253828460,396710850,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr295,fr294,fr288,fr292,fr293],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,3761446791,396710850,3761446791,1253828460,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr134,fr296,fr288,fr289,fr290],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr134,fr296,fr288,fr295,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr134,fr296,fr288,fr140,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr140,fr296,fr288,fr292,fr293],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,3761446791,396710850,3761446791,1253828460,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr134,fr296,fr288,fr289,fr290],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr134,fr296,fr288,fr295,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr134,fr296,fr288,fr140,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr140,fr134,fr296,fr288,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,3761446791,1253828460,396710850,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr140,fr296,fr288,fr292,fr293],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,3761446791,396710850,3761446791,1253828460,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr292,fr296,fr288,fr289,fr290],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr292,fr296,fr288,fr295,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr292,fr296,fr288,fr140,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr3,fr102,fr13,fr4,fr5,fr6,fr281,fr143,fr286,fr149,fr297,fr110,fr296,fr288,fr293],[2,140110130,320637286,667884201,654905876,654905876,20000,50189170,272893284,1718880962,334354256,922058933,371895526,192438103,83588564,273029820,26447390,83588564,61562260]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr292,fr296,fr288,fr289,fr290],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr292,fr296,fr288,fr295,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr97,fr286,fr292,fr296,fr288,fr140,fr291],[30,2101651950,4809559290,13818673686,8227005862,9404288804,13167079248,13167079248,300000,752837550,4093399260,5641498360,15965499348,12265415106,1253828460,396710850,3761446791,3761446791,923433900]⟩,⟨[fr275,fr1,fr35,fr2,fr3,fr102,fr13,fr4,fr5,fr6,fr281,fr143,fr286,fr149,fr297,fr110,fr296,fr288,fr293],[2,140110130,320637286,667884201,654905876,654905876,20000,50189170,272893284,1718880962,334354256,922058933,371895526,192438103,83588564,273029820,26447390,83588564,61562260]⟩]
private theorem frk22:FQ.allOk 18 frc22=true:=by decide +kernel
private noncomputable def frc23:List FQ.C:=[⟨[fr275,fr1,fr35,fr2,fr3,fr102,fr13,fr4,fr5,fr6,fr281,fr143,fr286,fr149,fr297,fr110,fr296,fr288,fr293],[2,140110130,320637286,667884201,654905876,654905876,20000,50189170,272893284,1718880962,334354256,922058933,371895526,192438103,83588564,273029820,26447390,83588564,61562260]⟩,⟨[fr275,fr35,fr2,fr3,fr102,fr13,fr4,fr5,fr143,fr96,fr98,fr286,fr149,fr304,fr109,fr305,fr303,fr148,fr141],[3,339883080,1323128418,815181686,815181686,30000,75283755,409339926,846224754,210165195,141072849,223489033,803240678,125382846,513889221,92343390,39671085,310069626,119013255]⟩]
private theorem frk23:FQ.allOk 18 frc23=true:=by decide +kernel
private noncomputable def frc24:List FQ.C:=[⟨[fr275,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr96,fr123,fr14,fr297,fr109,fr298,fr299,fr288,fr300],[30,4809559290,13818673686,8227005862,9404288804,7034371695,7034371695,300000,752837550,4093399260,5641498360,2101651950,6132707553,529382019,724446441,18067151298,923433900,396710850,2571314241,1190132550]⟩,⟨[fr275,fr35,fr2,fr21,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr143,fr96,fr123,fr297,fr109,fr298,fr299,fr288,fr301],[18,2885735574,7234003362,2011906442,4866667384,4220623017,4220623017,180000,451702530,2456039556,2575003640,1214843064,1260991170,3151024107,752297076,10525006350,554060340,238026510,1860417756,714079530]⟩,⟨[fr275,fr35,fr2,fr22,fr280,fr3,fr102,fr13,fr4,fr5,fr281,fr86,fr96,fr123,fr297,fr109,fr302,fr303,fr301,fr288],[15,2404779645,7697440605,2424709967,2187214343,3337123593,3337123593,150000,376418775,2046699630,2700707677,360124509,1050825975,2248050674,626914230,7457368125,461716950,198355425,923433900,1221980505]⟩]
private theorem frk24:FQ.allOk 19 frc24=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalG32At32x65_0:MixRules62 .psi 32 ⟨17547086,17848850,-16765892,4423612,9428956,-11835856,-3257110,0,945316,25687974,252019,1449180,-5217718,0,619825,0,238578⟩ 98545:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 0 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,z0x0,z0x1,z0x3,d0x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 1 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,z0x0,z0x1,z0x3,d0x4,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 2 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 3 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 4 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 5 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 6 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 7 ⟨ζ,z0x0,d0x0,trivial⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 8 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 9 ⟨ζ,z0x0,d0x0,trivial⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.pay.pos,av,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.b0,h.limit,h.pay.pos,ut,ez,z0x0,z0x1,d0x1,d1x0,d2x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 2 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.b0,h.limit,h.pay.pole.1,re,ut,ezr,erz,z0x0,z0x1,d0x1,d1x0,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 4 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,ut,erz,z0x0,z0x1,d0x1,d1x0,d2x0,d2x2,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x1,d1x0,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 6 ⟨ζ,h.q.hc,h.q.hL,h.b0,h.limit,h.pay.pole.1,re,ut,ez,ezr,erz,z0x0,z0x1,d0x1,d1x0,d2x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.pay.pos,h.pay.floor,av,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d1x1,trivial⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1,d1x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,uv,ez,ezr,z0x0,z0x1,d0x1,d1x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 10 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 12 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.b0,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x2,d2x3,trivial⟩
     ·rcases step53 p (62) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 13 ⟨ζ,h.q.hc,h.q.hL,h.b0,h.limit,re,ut,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,d3x0,d4x0,d5x0,trivial⟩
        ·rcases step53 a (3) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 14 ⟨ζ,h.q.hc,h.q.hL,h.b0,ut,ez,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,d3x0,d4x0,d5x0,d6x0,trivial⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ⟨ζ,ay,d6x0,d7x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.limit,h.oddLimit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,d7x0,trivial⟩
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 15 ⟨ζ,h.q.he.1,h.q.hv.2,z0x0,d1x0,d2x3,d3x0,d4x0,d4x1,vr,trivial⟩
      ·rcases step53 a (2) with d4x0|d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.b0,h.pay.pole.1,un,ue,ay,ezr,erz,z0x0,z0x1,d0x1,d2x3,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.b0,h.pay.pole.1,h.oddLimit,un,ez,ezr,erz,z0x0,z0x1,d0x1,d2x3,d4x0,d5x0,trivial⟩
       ·rcases step53 e (0) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0,d5x0,d6x0,trivial⟩
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 17 ⟨ζ,d4x0,d6x1,trivial⟩
        ·rcases step53 p (88) with d6x0|d6x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 18 ⟨ζ,h.q.hv.1,ez,z0x0,d1x0,d4x0,d5x0,d6x0,d7x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,d5x0,d7x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,re,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d5x0,d6x0,trivial⟩
     ·rcases step53 k (8) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 20 ⟨ζ,h.q.hc,h.q.hL,h.b0,h.limit,h.pay.pole.1,re,ut,ez,ezr,erz,z0x0,z0x1,d0x1,d2x3,d3x0,trivial⟩
      ·rcases step53 p (87) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 a (2) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 21 ⟨ζ,h.q.hc,h.q.hL,h.b0,re,ut,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,d3x0,d4x0,d5x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 22 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,ut,z0x0,z0x1,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,trivial⟩
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 23 ⟨ζ,h.q.he.1,h.q.hv.2,z0x0,d1x0,d2x3,d4x0,d5x0,d5x1,vr,trivial⟩
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 24 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,un,ue,ezr,z0x0,z0x1,d0x1,d1x0,d2x3,d3x0,d5x0,trivial⟩
        ·rcases step53 p (88) with d6x0|d6x0
         ·rcases step53 r (1) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 25 ⟨ζ,h.q.hc,h.q.hL,h.b0,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x1,d1x0,d3x0,d5x0,d6x0,d7x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 11 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0,d7x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 26 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.limit,ut,ezr,erz,z0x0,z0x1,d0x1,d2x0,d5x0,d6x0,trivial⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 27 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.pay.pos,av,ezr,erz,hz.hw,z0x0,z0x1,d0x2,d1x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 28 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.b0,h.limit,h.pay.pos,ut,ez,z0x0,z0x1,d0x2,d1x0,d2x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 29 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.limit,ut,erz,z0x0,z0x1,d0x2,d1x0,d2x0,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.b0,h.limit,h.pay.pole.1,re,ut,ezr,erz,z0x0,z0x1,d0x2,d1x0,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 31 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,ut,erz,z0x0,z0x1,d0x2,d1x0,d2x0,d2x2,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 32 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x2,d1x0,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 33 ⟨ζ,h.q.hc,h.q.hL,h.b0,h.limit,h.pay.pole.1,re,ut,ez,ezr,erz,z0x0,z0x1,d0x2,d1x0,d2x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 34 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.pay.pos,h.pay.floor,av,ezr,erz,hz.hw,z0x0,z0x1,d0x2,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk3 35 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.pay.pole.1,ezr,erz,az,hz.hw,z0x0,z0x1,d0x2,d1x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 12 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 13 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 14 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 15 ⟨ζ,z0x0,d0x0,trivial⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 16 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 17 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 18 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 19 ⟨ζ,z0x0,d0x0,trivial⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 0 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.pay.pos,um,ut,ez,az,hz.hw,z0x0,z0x1,d0x1,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.pole.1,ut,av,ez,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 20 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 21 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 22 ⟨ζ,z0x0,d0x0,trivial⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 23 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 24 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 25 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 26 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 3 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.pay.floor,um,rb,ez,ezr,erz,az,z0x0,z0x1,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 27 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 28 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 29 ⟨ζ,z0x0,d0x0,trivial⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 30 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 31 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 32 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 33 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 34 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk1 35 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,d0x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 0 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,d0x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 1 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.pay.pos,ut,uk,ez,kz,kwz,z0x1,d0x0,d0x1,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 4 ⟨ζ,h.q.hL,h.q.hi,h.q.hK,h.b0,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,av,uk,cm,hg,ie,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 4 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,cm,hg,ie,z0x1,d0x0,d1x0,d1x2,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 5 ⟨ζ,z0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 6 ⟨ζ,z0x0,d1x0,trivial⟩
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 5 ⟨ζ,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 6 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x2,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 7 ⟨ζ,z0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 8 ⟨ζ,z0x0,d1x0,trivial⟩
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 9 ⟨ζ,z0x0,d1x0,trivial⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 10 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,d1x2,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 7 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d1x2,d2x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 11 ⟨ζ,z0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 12 ⟨ζ,z0x0,d1x0,trivial⟩
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 13 ⟨ζ,d0x0,d2x0,trivial⟩
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 14 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 15 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,ie,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 16 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 17 ⟨ζ,z0x0,d3x0,trivial⟩
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 18 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 19 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,ie,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 20 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 21 ⟨ζ,z0x0,d3x0,trivial⟩
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 22 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 23 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,ie,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 24 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 25 ⟨ζ,z0x0,d3x0,trivial⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 26 ⟨ζ,d0x0,d2x0,trivial⟩
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 27 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 8 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 28 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 29 ⟨ζ,z0x0,d3x0,trivial⟩
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 30 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 9 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 31 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 32 ⟨ζ,z0x0,d3x0,trivial⟩
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 33 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 10 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 34 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 35 ⟨ζ,z0x0,d3x0,trivial⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 0 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 1 ⟨ζ,z0x0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 2 ⟨ζ,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,cm,hg,ie,gr,z0x0,z0x2,d0x1,d0x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 11 ⟨ζ,h.q.hL,h.q.hi,h.b0,h.pay.floor,um,ut,uv,av,cm,hg,ie,gr,hw,z0x2,d0x0,d0x1,trivial⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 3 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 4 ⟨ζ,z0x0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 5 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 12 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,z0x0,z0x2,d0x1,trivial⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 6 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 7 ⟨ζ,z0x0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 8 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 13 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,z0x0,z0x1,d0x1,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 0 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,wax1,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 1 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 2 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 3 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 14 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,hL,wax0,wax1,d1x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 15 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 17 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x0,d2x2,trivial⟩
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 18 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,hL,wax1,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 4 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,hg,hs,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 5 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 6 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 19 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,hL,wax1,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 20 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 21 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 22 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x0,d2x2,trivial⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 7 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 8 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 9 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d1x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 10 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 11 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 23 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax3,d1x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 24 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax3,d1x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 25 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 27 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 12 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d1x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 13 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 28 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 29 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax3,d1x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 31 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 14 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 15 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 16 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 17 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 18 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 19 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 20 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 0 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,hg,ie,hs,lmu2,wax0,wax3,d0x0,d1x0,d2x0,d2x2,trivial⟩
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 32 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 33 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 21 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d1x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 22 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 34 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 35 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 0 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 1 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 23 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 24 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 25 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 26 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,ur,ie,hs,lmu2,g0x0,wax2,d0x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 27 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 28 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 29 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 30 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,ur,ie,hs,lmu2,g0x0,wax2,d0x0,d2x2,trivial⟩
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 2 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 3 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 1 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,hg,ie,hs,lmu,wax0,wax2,d0x0,d1x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 31 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,ur,ie,hs,lmu,g0x0,wax2,d1x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 4 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 5 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 6 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 9 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ur,ie,hs,g0x0,wax0,wax2,d2x2,trivial⟩
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 2 ⟨ζ,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 3 ⟨ζ,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,ur,cm,hs,lmu2,g0x0,y2,y,d0x0,d1x0,trivial⟩
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 4 ⟨ζ,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hs,lmu2,lmu,g0x0,y2,y,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 32 ⟨ζ,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ur,cm,ie,hs,rv,lmu2,g0x0,y2,y,d0x0,d1x0,trivial⟩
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 7 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 8 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 10 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 11 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 9 ⟨ζ,h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,d0x2,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 12 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 13 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 14 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 15 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 16 ⟨ζ,wax0,d0x0,trivial⟩
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 17 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 18 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 19 ⟨ζ,wax0,d0x0,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
     ·rcases step53 r (28) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 10 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,d0x1,d1x0,d2x0,trivial⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 20 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,d0x1,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,hg,high.eq,wax0,wax1,d0x1,d2x1,d2x2,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 21 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 22 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 23 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 24 ⟨ζ,wax0,d0x0,trivial⟩
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 25 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 26 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 27 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 28 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 13 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax3,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 29 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 30 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 31 ⟨ζ,wax0,d0x0,trivial⟩
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 32 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 33 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 34 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 35 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 0 ⟨ζ,wax0,d0x0,trivial⟩
    ·rcases step53 r (22) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 14 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 15 ⟨ζ,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0,trivial⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 16 ⟨ζ,h.q.he.2,hg,high.eq,wax0,d3x0,d4x1,d4x3,trivial⟩
       ·rcases step53 w (42) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 2 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d4x0,trivial⟩
        ·rcases step53 k (21) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d0x2,d2x0,d4x0,d5x0,trivial⟩
      ·rcases step53 k (21) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 17 ⟨ζ,h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d2x2,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 18 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,um,hg,high.eq,wax0,wax2,d0x2,d2x1,d2x2,d3x0,d4x0,trivial⟩
       ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 5 ⟨ζ,d2x1,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 19 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pos,um,high.eq,g0x0,wax0,wax2,d0x2,d2x2,d3x0,d4x1,d4x2,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 6 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 7 ⟨ζ,wax0,d0x0,trivial⟩
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 8 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 9 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 10 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 11 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 12 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 13 ⟨ζ,wax0,d0x0,trivial⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 20 ⟨ζ,h.q.hc,h.q.hv.1,h.b0,h.pay.pos,un,av,hg,lm,high.eq,high.w2,wax0,wax1,wax2,d0x2,d1x1,d2x0,trivial⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (26) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 21 ⟨ζ,h.q.hc,h.q.hv.1,h.b0,h.pay.pos,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d3x0,d4x0,trivial⟩
        ·rcases step53 T (11) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 22 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d3x0,d4x0,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 23 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x0,d3x0,d4x0,d5x0,trivial⟩
       ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 24 ⟨ζ,h.q.hc,h.b0,h.pay.pos,uv,hg,ie,lm,high.eq,wax0,wax1,wax2,d0x2,d1x1,d3x0,d3x2,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 25 ⟨ζ,h.q.hc,h.q.he.1,h.b0,h.pay.floor,uv,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x1,d3x0,d4x0,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 26 ⟨ζ,h.q.hc,h.q.hv.1,h.q.ha,h.b0,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x3,d2x0,trivial⟩
      ·rcases step53 p (79) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 27 ⟨ζ,h.q.hc,h.b0,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3,d2x0,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 28 ⟨ζ,h.q.hv.2,ie,high.eq,g0x0,wax0,d1x3,d2x0,d3x0,d4x0,d4x1,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 29 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d2x0,d3x0,trivial⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 30 ⟨ζ,h.q.hc,h.q.hi,h.q.ha,h.b0,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 31 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 32 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 33 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 14 ⟨ζ,wax0,d0x0,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 15 ⟨ζ,wax0,d0x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 16 ⟨ζ,wax0,d0x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 17 ⟨ζ,wax0,d0x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 18 ⟨ζ,wax0,d0x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 19 ⟨ζ,wax0,d0x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 20 ⟨ζ,wax0,d0x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 21 ⟨ζ,wax0,d0x0,trivial⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 34 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1,d1x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 35 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,ut,high.eq,high.w2,g0x0,wax0,y7,d0x1,d1x0,d1x1,d1x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,ut,ie,lm,high.w2,high.w5,g0x0,wax0,y7,d0x1,d1x0,d1x1,d1x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 1 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d1x1,d1x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 2 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d1x1,d1x3,trivial⟩
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 22 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 23 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 24 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 25 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 26 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 27 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 28 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 3 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1,d1x1,trivial⟩
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 29 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 30 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 31 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 32 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 33 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 34 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 35 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 4 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1,trivial⟩
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 0 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 1 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 2 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 3 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 4 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 5 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 6 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,ut,ie,lm,high.w2,high.w5,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1,trivial⟩
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 7 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 8 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 9 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 10 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 11 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 12 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 13 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 6 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1,trivial⟩
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 14 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 15 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 16 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 17 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 18 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 19 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 20 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 7 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 8 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 9 ⟨ζ,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 10 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 11 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 12 ⟨ζ,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,lm,high.w2,g0x0,g0x1,y,y2,d0x0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 13 ⟨ζ,h.q.hL,h.q.he.1,h.b0,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 14 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,high.eq,high.w2,g0x1,y,y2,trivial⟩
theorem cLocalG32At32x65_1:MixRules62 .psi 32 ⟨1749103091,1786704536,-1678353542,434880934,951764641,1386645510,-324495875,0,96087264,10,25227644,145058969,-525004201,0,61899026,0,30823122⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 0 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.pay.pos,h.pay.pole.1,ur,ezr,kz,z0x0,z0x1,z0x3,trivial⟩
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 2 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.pay.pos,av,ezr,erz,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 3 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.limit,h.pay.pos,ut,z0x0,z0x1,d0x0,d1x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 4 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.limit,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 5 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d0x0,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 6 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x2,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 7 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x0,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 8 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x0,d1x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 9 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.pay.pos,h.pay.floor,av,ezr,erz,z0x0,z0x1,d0x1,trivial⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 10 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,av,ezr,erz,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 11 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.limit,h.pay.pole.1,un,uv,ezr,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 12 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 13 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 14 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.b0,ut,erz,z0x0,z0x1,d1x0,d1x2,d1x3,trivial⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 15 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,trivial⟩
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 16 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,vr,vw,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 21 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.b0,h.limit,h.pay.pole.1,h.oddLimit,un,ay,ezr,erz,z0x0,z0x1,d0x0,d1x3,trivial⟩
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 17 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.pay.pos,um,ut,erz,az,z0x0,z0x1,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 18 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.b0,h.pay.floor,ezr,erz,z0x0,z0x1,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 19 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.pay.pole.1,ut,av,ezr,erz,z0x0,z0x1,d0x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 20 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.pay.floor,um,rb,ezr,erz,az,hz.hw,z0x0,z0x1,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 1 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pos,ut,uv,uk,kz,kwz,z0x0,z0x1,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 22 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.pay.pos,h.pay.pole.1,h.pay.floor,av,uk,cm,hg,ie,z0x1,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 23 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,trivial⟩
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 21 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,d1x0,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (17) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 24 ⟨ζ,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,z0x0,z0x1,d1x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 25 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,cm,ie,z0x0,z0x1,d1x0,d2x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 22 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,cm,ie,gr,z0x0,z0x1,d0x0,trivial⟩
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 23 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 24 ⟨ζ,h.q.he.1,h.q.hi,h.b0,h.pay.pos,um,ut,cm,hg,ie,ef,gr,z0x0,z0x2,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 26 ⟨ζ,h.q.hL,h.q.hi,h.b0,h.pay.floor,um,ut,uv,av,cm,ie,gr,her,hw,z0x2,d0x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 27 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,z0x0,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 28 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,z0x0,z0x1,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 33 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,lmu2,wax0,wax1,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 29 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,hL,wax0,wax1,d1x0,trivial⟩
    ·rcases nu with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 34 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,lmu2,wax0,wax1,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 15 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,lmu2,wax0,wax1,d0x0,d1x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 16 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 30 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax3,d0x0,trivial⟩
   ·rcases nu2 with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 17 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,ur,ie,hs,lmu2,g0x0,wax3,d0x0,trivial⟩
    ·rcases eqn2 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 31 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 32 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 33 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 25 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ur,ie,hs,g0x0,wax3,d1x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 26 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ur,ie,hs,g0x0,wax0,wax2,trivial⟩
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 18 ⟨ζ,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu,g0x0,y,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 35 ⟨ζ,h.q.he.1,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hs,rv,lmu2,g0x0,y,d0x0,d1x0,trivial⟩
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 0 ⟨ζ,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hs,lmu2,lmu,g0x0,y,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 34 ⟨ζ,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ur,cm,ie,hs,rv,lmu,g0x0,y,d1x0,trivial⟩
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 35 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 0 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 1 ⟨ζ,h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 2 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,d0x0,d1x0,trivial⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 27 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 4 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,hg,high.eq,wax0,wax1,d1x1,d1x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 5 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax3,trivial⟩
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 6 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 7 ⟨ζ,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0,trivial⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 28 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 8 ⟨ζ,h.q.he.2,hg,high.eq,wax0,d2x0,d3x1,d3x3,trivial⟩
      ·rcases step53 w (42) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 29 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d1x0,d2x0,d3x0,trivial⟩
       ·rcases step53 k (21) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d1x0,d2x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 31 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d1x0,d3x0,d4x0,trivial⟩
     ·rcases step53 k (21) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 9 ⟨ζ,h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x2,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,um,hg,high.eq,wax0,wax2,d1x1,d1x2,d2x0,d3x0,trivial⟩
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 32 ⟨ζ,d1x1,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 11 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pos,um,high.eq,g0x0,wax0,wax2,d1x2,d2x0,d3x1,d3x2,trivial⟩
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 12 ⟨ζ,h.q.hc,h.q.hv.1,h.b0,h.pay.pos,un,av,hg,lm,high.eq,high.w2,wax0,wax1,wax2,d0x1,d1x0,trivial⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (26) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 13 ⟨ζ,h.q.hc,h.q.hv.1,h.b0,h.pay.pos,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x1,d1x0,d2x0,d3x0,trivial⟩
       ·rcases step53 T (11) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 14 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,ie,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d2x0,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 15 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0,d4x0,trivial⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 16 ⟨ζ,h.q.hc,h.b0,h.pay.pos,uv,hg,ie,lm,high.eq,wax0,wax1,wax2,d0x1,d2x0,d2x2,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 17 ⟨ζ,h.q.hc,h.q.he.1,h.b0,h.pay.floor,uv,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x1,d2x0,d3x0,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 18 ⟨ζ,h.q.hc,h.q.hv.1,h.q.ha,h.b0,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,trivial⟩
     ·rcases step53 p (79) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 19 ⟨ζ,h.q.hc,h.b0,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 20 ⟨ζ,h.q.hv.2,ie,high.eq,g0x0,wax0,d0x3,d1x0,d2x0,d3x0,d3x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 21 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 22 ⟨ζ,h.q.hc,h.q.hi,h.q.ha,h.b0,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 23 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 24 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 25 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 26 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 27 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,ut,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 28 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,ut,ie,lm,high.w2,high.w5,g0x0,wax0,y7,d0x0,d0x1,d0x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 29 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 30 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,trivial⟩
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 31 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 32 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 33 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,ut,ie,lm,high.w2,high.w5,g0x0,wax1,ge8,d0x0,d0x1,d0x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 34 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 35 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 0 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 1 ⟨ζ,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,g0x1,y,d0x0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 2 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 3 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 4 ⟨ζ,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,lm,high.w2,g0x0,g0x1,y,d0x0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 5 ⟨ζ,h.q.hL,h.q.he.1,h.b0,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 6 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,high.eq,high.w2,g0x1,y,trivial⟩
theorem cLocalG32At32x65_2:MixRules62 .psi 32 ⟨1777330381,1777330381,-1669426983,468958113,910373409,-1379324503,-346223573,0,70055065,1539643146,25094585,136446642,-470869166,10000,41794282,0,13223695⟩ 30781130:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 7 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,d0x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 8 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,d0x3,d0x4,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 9 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 10 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 11 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 12 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 13 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 14 ⟨ζ,z0x0,d0x0,trivial⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 15 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 16 ⟨ζ,z0x0,d0x0,trivial⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 19 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,ezr,erz,az,z0x0,z0x1,d0x1,d1x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,ut,ez,z0x0,z0x1,d0x1,d1x0,d2x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 21 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 22 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x1,d1x0,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 23 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,re,ut,erz,z0x0,z0x1,d0x1,d1x0,d2x0,d2x2,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 24 ⟨ζ,h.q.hc,h.q.hL,h.cz,h.limit,h.pay.pole.1,re,ut,ez,ezr,erz,z0x0,z0x1,d0x1,d1x0,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 25 ⟨ζ,h.q.hc,h.q.hL,h.cz,h.limit,re,ut,ez,ezr,erz,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 26 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,h.pay.floor,av,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d1x1,trivial⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 27 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,av,ezr,erz,z0x0,z0x1,d0x1,d1x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 28 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,z0x0,z0x1,d0x1,d1x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 29 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 30 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 31 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.cz,re,ut,ue,erz,z0x0,z0x1,d0x1,d2x0,d2x2,d2x3,trivial⟩
     ·rcases step53 p (62) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 32 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.cz,re,ut,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,d3x0,d4x0,d5x0,trivial⟩
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 33 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.cz,h.limit,ut,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0,d4x0,d5x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 34 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,d3x0,d6x0,trivial⟩
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 35 ⟨ζ,h.q.he.1,h.q.hv.2,z0x0,d1x0,d2x3,d3x0,d4x0,d4x1,vr,trivial⟩
      ·rcases step53 a (2) with d4x0|d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.cz,h.pay.pole.1,un,ue,ay,ezr,erz,z0x0,z0x1,d0x1,d2x3,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.oddLimit,re,un,ezr,erz,z0x0,z0x1,d0x1,d2x3,d4x0,d5x0,trivial⟩
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 0 ⟨ζ,h.q.hc,h.q.hL,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,d3x0,d4x0,d5x0,trivial⟩
        ·rcases step53 p (88) with d6x0|d6x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 1 ⟨ζ,h.q.hv.1,ez,z0x0,d1x0,d4x0,d5x0,d6x0,d7x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,d5x0,d7x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 17 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.cz,re,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d5x0,d6x0,trivial⟩
     ·rcases step53 k (8) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.limit,re,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0,trivial⟩
      ·rcases step53 p (87) with d4x0|d4x0
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 4 ⟨ζ,h.q.hc,h.q.hL,h.cz,h.pay.pole.1,re,un,ezr,z0x0,z0x1,d0x1,d1x0,d2x3,d3x0,d4x0,d5x0,trivial⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 5 ⟨ζ,h.q.hc,h.q.hL,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x1,d1x0,d3x0,d4x0,d5x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 6 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,d3x0,d6x0,trivial⟩
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,un,ue,ezr,z0x0,z0x1,d0x1,d1x0,d2x3,d3x0,d5x0,trivial⟩
        ·rcases step53 p (88) with d6x0|d6x0
         ·rcases step53 r (1) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 8 ⟨ζ,h.q.hc,h.q.hL,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x1,d1x0,d3x0,d5x0,d6x0,d7x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 18 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0,d7x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 9 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d0x1,d2x0,d5x0,d6x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.pay.pos,h.pay.pole.1,h.pay.floor,re,av,ezr,erz,z0x0,z0x1,d0x1,d0x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 19 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 20 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 21 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 22 ⟨ζ,z0x0,d0x0,trivial⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 23 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 24 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 25 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 26 ⟨ζ,z0x0,d0x0,trivial⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 11 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,um,ut,ez,az,hz.hw,z0x0,z0x1,d0x1,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1,d1x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 27 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 28 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 29 ⟨ζ,z0x0,d0x0,trivial⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 30 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 31 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 32 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 33 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 14 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,um,rb,ezr,erz,az,z0x0,z0x1,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 34 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 35 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 0 ⟨ζ,z0x0,d0x0,trivial⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 1 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 2 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 3 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 4 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 5 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 6 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,d0x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 7 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,d0x1,d0x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 8 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uk,ez,kwz,z0x1,d0x0,d0x1,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 15 ⟨ζ,h.q.hL,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uk,cm,hg,ie,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 16 ⟨ζ,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,z0x1,d0x0,d1x0,d1x2,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 17 ⟨ζ,z0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 18 ⟨ζ,z0x0,d1x0,trivial⟩
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 3 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 4 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x2,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 19 ⟨ζ,z0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 20 ⟨ζ,z0x0,d1x0,trivial⟩
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 21 ⟨ζ,z0x0,d1x0,trivial⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 22 ⟨ζ,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,z0x0,z0x1,d1x2,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 5 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d1x2,d2x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 23 ⟨ζ,z0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 24 ⟨ζ,z0x0,d1x0,trivial⟩
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 25 ⟨ζ,d0x0,d2x0,trivial⟩
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 26 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 27 ⟨ζ,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 28 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 29 ⟨ζ,z0x0,d3x0,trivial⟩
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 30 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 31 ⟨ζ,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 32 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 33 ⟨ζ,z0x0,d3x0,trivial⟩
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 34 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 35 ⟨ζ,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 0 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 1 ⟨ζ,z0x0,d3x0,trivial⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 2 ⟨ζ,d0x0,d2x0,trivial⟩
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 3 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 6 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 4 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 5 ⟨ζ,z0x0,d3x0,trivial⟩
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 6 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 7 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 7 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 8 ⟨ζ,z0x0,d3x0,trivial⟩
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 9 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 8 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 10 ⟨ζ,z0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 11 ⟨ζ,z0x0,d3x0,trivial⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 12 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 13 ⟨ζ,z0x0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 14 ⟨ζ,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,her,z0x0,z0x2,d0x1,d0x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 9 ⟨ζ,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,ie,gr,her,hw,z0x2,d0x0,d0x1,trivial⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 15 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 16 ⟨ζ,z0x0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 17 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 10 ⟨ζ,h.q.hL,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x0,z0x2,d0x1,trivial⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 18 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 19 ⟨ζ,z0x0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 20 ⟨ζ,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 11 ⟨ζ,h.q.hL,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x0,z0x1,d0x1,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 5 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hL,wax1,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 6 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 7 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 8 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 12 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,hL,wax0,wax1,d1x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 13 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 14 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 15 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax1,d1x0,d2x0,d2x2,trivial⟩
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 16 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,hL,wax1,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 9 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 10 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 11 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 17 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,hL,wax1,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 18 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 19 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax1,d1x0,d2x1,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 20 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax1,d1x0,d2x0,d2x2,trivial⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 12 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 13 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 14 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d1x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 15 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 16 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 21 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax1,wax3,d1x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 22 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax1,wax3,d1x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 23 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 24 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 25 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 17 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d1x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 18 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 26 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 27 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 28 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax1,wax3,d1x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 29 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 19 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 20 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 21 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 22 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 23 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 24 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 25 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 30 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 31 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 32 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 26 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d1x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 27 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 33 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 34 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 35 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 0 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax3,d1x0,d2x0,d2x2,trivial⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 28 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 29 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 30 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 31 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ur,hk,rv,lmu2,g0x0,wax2,d0x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 32 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 33 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 34 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 35 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ur,hk,rv,lmu2,g0x0,wax2,d0x0,d2x2,trivial⟩
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 1 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 2 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 3 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk23 0 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ur,hk,rv,lmu,g0x0,wax2,d1x0,d2x2,trivial⟩
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 4 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 5 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 6 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 21 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,hk,rv,g0x0,wax0,wax2,d2x2,trivial⟩
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 0 ⟨ζ,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 1 ⟨ζ,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,cm,hs,lmu2,g0x0,y2,y,d0x0,d1x0,trivial⟩
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 2 ⟨ζ,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,uk,cm,hs,lmu,g0x0,y2,y,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk23 1 ⟨ζ,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hk,rv,lmu2,g0x0,y2,y,d0x0,d1x0,trivial⟩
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 7 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 8 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 22 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 23 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 9 ⟨ζ,h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,d0x2,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 24 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 25 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 26 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 27 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 28 ⟨ζ,wax0,d0x0,trivial⟩
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 29 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 30 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 31 ⟨ζ,wax0,d0x0,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
     ·rcases step53 r (28) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 10 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0,trivial⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x1,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 12 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d1x0,d3x2,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 13 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,d0x1,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 32 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 33 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 34 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 35 ⟨ζ,wax0,d0x0,trivial⟩
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 0 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 1 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 2 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 3 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 14 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax3,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 4 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 5 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 6 ⟨ζ,wax0,d0x0,trivial⟩
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 7 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 8 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 9 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 10 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 11 ⟨ζ,wax0,d0x0,trivial⟩
    ·rcases step53 r (22) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 15 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 16 ⟨ζ,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0,trivial⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 13 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 17 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,d0x2,d3x1,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 18 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax2,d0x2,d2x0,d2x1,d2x5,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 14 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 15 ⟨ζ,wax0,d0x0,trivial⟩
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 16 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 17 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 18 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 19 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 20 ⟨ζ,wax0,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 21 ⟨ζ,wax0,d0x0,trivial⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 19 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,av,hg,high.eq,high.w2,wax0,wax1,wax2,d0x2,d1x1,d3x0,trivial⟩
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (26) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 20 ⟨ζ,h.q.hc,h.q.hv.1,h.cz,h.pay.pos,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x1,d3x0,d4x0,d5x0,trivial⟩
         ·rcases step53 T (11) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 21 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d3x0,d4x0,d5x0,d6x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 22 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x0,d3x0,d4x0,d5x0,d6x0,trivial⟩
        ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
         ·rcases step53 T (10) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 23 ⟨ζ,h.q.hc,h.cz,um,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d4x2,d5x0,d6x0,trivial⟩
          ·rcases step53 i (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 24 ⟨ζ,h.q.hc,h.cz,h.pay.floor,um,lm,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d4x2,d5x0,d7x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 25 ⟨ζ,h.q.hc,h.cz,h.pay.pos,um,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x0,d3x0,d6x0,d7x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 26 ⟨ζ,h.q.hc,h.q.he.1,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d5x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 22 ⟨ζ,d1x0,d2x4,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·rcases step53 p (53) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 27 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d1x1,d1x3,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 28 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,hg,lm,high.w2,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0,trivial⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 29 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 30 ⟨ζ,h.q.hc,h.q.hi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x3,d2x0,d3x0,d3x1,d3x5,trivial⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 31 ⟨ζ,h.q.he.2,h.q.ha,hg,lm,d1x1,d2x0,d3x0,trivial⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 23 ⟨ζ,d1x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 32 ⟨ζ,h.q.hi,high.eq,g0x0,d1x1,d1x2,d2x0,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 33 ⟨ζ,h.q.hc,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d2x0,d4x1,d4x2,d4x3,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 34 ⟨ζ,h.q.hc,h.q.hi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d2x0,d3x0,d4x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 35 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 0 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 1 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 24 ⟨ζ,wax0,d0x0,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 25 ⟨ζ,wax0,d0x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 26 ⟨ζ,wax0,d0x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 27 ⟨ζ,wax0,d0x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 28 ⟨ζ,wax0,d0x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 29 ⟨ζ,wax0,d0x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 30 ⟨ζ,wax0,d0x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 31 ⟨ζ,wax0,d0x0,trivial⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1,d1x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1,d1x0,d1x1,d1x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x1,d1x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 5 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d1x1,d1x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 6 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d1x1,d1x3,trivial⟩
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 32 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 33 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 34 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 35 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 0 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 1 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 2 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1,d1x1,trivial⟩
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 3 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 4 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 5 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 6 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 7 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 8 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 9 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,ut,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1,trivial⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 10 ⟨ζ,ge8,d2x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 11 ⟨ζ,ge8,d2x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 12 ⟨ζ,ge8,d2x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 13 ⟨ζ,ge8,d2x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 14 ⟨ζ,ge8,d2x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 15 ⟨ζ,ge8,d2x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 16 ⟨ζ,ge8,d2x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 10 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1,trivial⟩
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 17 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 18 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 19 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 20 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 21 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 22 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 23 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 11 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1,trivial⟩
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 24 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 25 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 26 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 27 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 28 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 29 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 30 ⟨ζ,ge8,d1x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 12 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 13 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 14 ⟨ζ,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 15 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 16 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 17 ⟨ζ,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.w2,g0x0,g0x1,y,y2,d0x0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 18 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk21 19 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,high.eq,high.w2,g0x1,y,y2,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
