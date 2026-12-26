import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18063129 (.sub (.v 0) (.v 1))) (.mul 17676744 (.v 1))) (.mul (-16603074) (.v 2))) (.mul 5470941 (.v 3))) (.mul 8247645 (.sub (.v 4) (.v 5)))) (.mul (-13717986) (.v 6))) (.mul (-417908) (.sub (.v 7) (.v 5)))) (.mul 5252646 (.v 8))) (.mul 249583 (.v 9))) (.mul 2733663 (.v 10))) (.mul 2521266 (.v 11))) (.mul 380993 (.v 12))) (.mul 420208 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def fr16:FQ.R:=.le (.mul (-6) (.k 32)) (.v 13)
private noncomputable def fr17:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr20:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr21:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fr22:FQ.R:=.le (.mul (-4) (.k 32)) (.v 13)
private noncomputable def fr23:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr24:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr25:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr26:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr27:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr28:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr29:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr30:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr32:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr33:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr34:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr35:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr36:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr37:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr39:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr40:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr41:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr42:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr43:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr44:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr45:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr46:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr47:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fr48:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr49:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.v 9) (.k 62)
private noncomputable def fr51:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr52:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr53:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 32)
private noncomputable def fr54:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 40 (.v 3))) (.mul 10 (.v 7))) (.k 2)) (.mul 3 (.add (.add (.v 6) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr55:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr56:FQ.R:=.le (.v 6) (.k 62)
private noncomputable def fr57:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr58:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr59:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr60:FQ.R:=.le (.v 14) (.k 2)
private noncomputable def fr61:FQ.R:=.le (.add (.k 62) (.k 1)) (.v 9)
private noncomputable def fr62:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 14)
private noncomputable def fr63:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def fr64:FQ.R:=.le (.v 9) (.k 88)
private noncomputable def fr65:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def fr66:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 9)
private noncomputable def fr67:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr68:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr70:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr71:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr72:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 32))
private noncomputable def fr73:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 3))
private noncomputable def fr74:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fr75:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr76:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr77:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr78:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr79:FQ.R:=.le (.v 4) (.k 8)
private noncomputable def fr80:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 4)
private noncomputable def fr81:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr82:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr83:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr84:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr85:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr86:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr87:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr88:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def fr89:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr90:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr91:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr92:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr93:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr94:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr95:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def fr96:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr97:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18063129 (.sub (.v 0) (.v 1))) (.mul 17676744 (.v 1))) (.mul (-16603074) (.v 2))) (.mul 5470941 (.v 3))) (.mul 8247645 (.sub (.v 4) (.v 5)))) (.mul (-13717986) (.v 6))) (.mul (-417908) (.sub (.v 7) (.v 5)))) (.mul 5252646 (.v 8))) (.mul 16248754 (.v 6))) (.mul 249583 (.v 9))) (.mul 2733663 (.v 10))) (.mul (-7827037) (.v 14))) (.mul 2521266 (.v 11))) (.mul 380993 (.v 12))) (.mul 420208 (.v 13))) (.k 0)
private noncomputable def fr98:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr99:FQ.R:=.le (.sub (.v 14) (.k 32)) (.v 8)
private noncomputable def fr100:FQ.R:=.le (.k 32) (.v 14)
private noncomputable def fr101:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr102:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr103:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18063129 (.sub (.v 0) (.v 1))) (.mul 17676744 (.v 1))) (.mul (-16603074) (.v 2))) (.mul 5470941 (.v 3))) (.mul 8247645 (.sub (.v 4) (.v 5)))) (.mul (-13717986) (.v 6))) (.mul (-417908) (.sub (.v 7) (.v 5)))) (.mul 5252646 (.v 8))) (.mul 16248754 (.v 6))) (.mul 249583 (.v 9))) (.mul 2733663 (.v 10))) (.mul (-7827037) (.v 15))) (.mul 2521266 (.v 11))) (.mul 380993 (.v 12))) (.mul 420208 (.v 13))) (.k 0)
private noncomputable def fr104:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr105:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 8)
private noncomputable def fr106:FQ.R:=.le (.k 32) (.v 15)
private noncomputable def fr107:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr108:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr109:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr110:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr111:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fr112:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr113:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def fr114:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def fr115:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr116:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr117:FQ.R:=.le (.mul 3 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr118:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr119:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def fr120:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def fr121:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr122:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def fr123:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr124:FQ.R:=.le (.v 16) (.mul 2 (.k 32))
private noncomputable def fr125:FQ.R:=.le (.mul 2 (.k 32)) (.v 12)
private noncomputable def fr126:FQ.R:=.le (.mul 0 (.k 32)) (.v 13)
private noncomputable def fr127:FQ.R:=.le (.v 15) (.mul 2 (.k 32))
private noncomputable def fr128:FQ.R:=.le (.v 16) (.mul 3 (.k 32))
private noncomputable def fr129:FQ.R:=.le (.mul 7 (.k 32)) (.v 13)
private noncomputable def fr130:FQ.R:=.le (.v 15) (.mul 3 (.k 32))
private noncomputable def fr131:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr132:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr133:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr134:FQ.R:=.eq (.v 14) (.k 32)
private noncomputable def fr135:FQ.R:=.le (.mul 4 (.k 32)) (.v 12)
private noncomputable def fr136:FQ.R:=.le (.mul 15 (.k 32)) (.v 13)
private noncomputable def fr137:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr138:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 12)
private noncomputable def fr139:FQ.R:=.le (.mul 2 (.k 32)) (.v 15)
private noncomputable def fr140:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def fr141:FQ.R:=.le (.mul 2 (.k 32)) (.v 0)
private noncomputable def fr142:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def fr143:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 12)
private noncomputable def fr144:FQ.R:=.le (.mul 2 (.k 32)) (.v 14)
private noncomputable def fr145:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul 2 (.v 15))) (.v 13)
private noncomputable def fr146:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr147:FQ.R:=.eq (.v 14) (.mul 3 (.k 32))
private noncomputable def fr148:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr149:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 14)) (.k 32))
private noncomputable def fr150:FQ.R:=.le (.mul 4 (.v 14)) (.v 12)
private noncomputable def fr151:FQ.R:=.le (.mul 4 (.v 14)) (.v 15)
private noncomputable def fr152:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def fr153:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr154:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def fr155:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr156:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr157:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 32))
private noncomputable def fr158:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 32))
private noncomputable def fr159:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr160:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def fr161:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def fr162:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def fr163:FQ.R:=.le (.mul 3 (.k 32)) (.v 13)
private noncomputable def fr164:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr165:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr166:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def fr167:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr168:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 32))
private noncomputable def fr169:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def fr170:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr171:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def fr172:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr173:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fr174:FQ.R:=.eq (.v 15) (.k 32)
private noncomputable def fr175:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def fr176:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fr177:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr179:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr180:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def fr181:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def fr182:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 32))
private noncomputable def fr183:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr184:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr185:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 11))
private noncomputable def fr186:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr187:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr188:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr189:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def fr190:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr191:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 3))
private noncomputable def fr192:FQ.R:=.eq (.v 8) (.k 32)
private noncomputable def fr193:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 32))
private noncomputable def fr194:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.v 4)) (.v 7))
private noncomputable def fr195:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 7))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 7)))) (.mul 2 (.v 6))
private noncomputable def fr196:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 10))
private noncomputable def fr197:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def fr198:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr199:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def fr200:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def fr201:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)))) (.mul 2 (.v 9))
private noncomputable def fr202:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr203:FQ.R:=.le (.v 9) (.k 79)
private noncomputable def fr204:FQ.R:=.le (.add (.k 79) (.k 1)) (.v 9)
private noncomputable def fr205:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr206:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr207:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr208:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr209:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 10))
private noncomputable def fr210:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr211:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr212:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr213:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr214:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr215:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fr216:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr217:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr218:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr219:FQ.R:=.eq (.v 15) (.mul 2 (.k 32))
private noncomputable def fr220:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr221:FQ.R:=.eq (.v 15) (.mul 3 (.k 32))
private noncomputable def fr222:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr223:FQ.R:=.le (.mul 4 (.k 32)) (.v 15)
private noncomputable def fr224:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17773454 (.sub (.v 0) (.v 1))) (.mul 17773354 (.v 1))) (.mul (-16694470) (.v 2))) (.mul 6571981 (.v 3))) (.mul 7221814 (.sub (.v 4) (.v 5)))) (.mul (-13793195) (.v 6))) (.mul (-1339487) (.sub (.v 7) (.v 5)))) (.mul 2406226 (.v 8))) (.mul 250950 (.v 9))) (.mul 1504247 (.v 10))) (.mul 1283510 (.v 11))) (.mul 414185 (.v 12))) (.mul 535521 (.v 14))) (.mul 213915 (.v 13))) (.k 0)
private noncomputable def fr225:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17773454 (.sub (.v 0) (.v 1))) (.mul 17773354 (.v 1))) (.mul (-16694470) (.v 2))) (.mul 6571981 (.v 3))) (.mul 7221814 (.sub (.v 4) (.v 5)))) (.mul (-13793195) (.v 6))) (.mul (-1339487) (.sub (.v 7) (.v 5)))) (.mul 2406226 (.v 8))) (.mul 250950 (.v 9))) (.mul 1504247 (.v 10))) (.mul 1283510 (.v 11))) (.mul 414185 (.v 12))) (.mul 535521 (.v 15))) (.mul 213915 (.v 13))) (.k 0)
private noncomputable def fr226:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def fr227:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr228:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr229:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr230:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17773454 (.sub (.v 0) (.v 1))) (.mul 17773354 (.v 1))) (.mul (-16694470) (.v 2))) (.mul 6571981 (.v 3))) (.mul 7221814 (.sub (.v 4) (.v 5)))) (.mul (-13793195) (.v 6))) (.mul (-1339487) (.sub (.v 7) (.v 5)))) (.mul 2406226 (.v 8))) (.mul 250950 (.v 9))) (.mul 1504247 (.v 10))) (.mul 1283510 (.v 11))) (.mul 414185 (.v 12))) (.mul 535521 (.v 16))) (.mul 213915 (.v 13))) (.k 0)
private noncomputable def fr231:FQ.R:=.le (.mul (-2) (.k 32)) (.v 16)
private noncomputable def fr232:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 7)
private noncomputable def fr233:FQ.R:=.le (.v 6) (.k 88)
private noncomputable def fr234:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def fr235:FQ.R:=.le (.v 9) (.k 87)
private noncomputable def fr236:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 4)
private noncomputable def fr237:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 9)
private noncomputable def fr238:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr239:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr240:FQ.R:=.le (.neg (.k 32)) (.v 14)
private noncomputable def fr241:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr242:FQ.R:=.le (.neg (.k 32)) (.v 16)
private noncomputable def fr243:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr244:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr245:FQ.R:=.le (.neg (.k 32)) (.v 15)
private noncomputable def fr246:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def fr247:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17773454 (.sub (.v 0) (.v 1))) (.mul 17773354 (.v 1))) (.mul (-16694470) (.v 2))) (.mul 6571981 (.v 3))) (.mul 7221814 (.sub (.v 4) (.v 5)))) (.mul (-13793195) (.v 6))) (.mul (-1339487) (.sub (.v 7) (.v 5)))) (.mul 2406226 (.v 8))) (.mul 50 (.v 6))) (.mul 250950 (.v 9))) (.mul 1504247 (.v 10))) (.mul (-6471978) (.v 14))) (.mul 1283510 (.v 11))) (.mul 414185 (.v 12))) (.mul 535521 (.v 15))) (.mul 213915 (.v 13))) (.k 0)
private noncomputable def fr248:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17773454 (.sub (.v 0) (.v 1))) (.mul 17773354 (.v 1))) (.mul (-16694470) (.v 2))) (.mul 6571981 (.v 3))) (.mul 7221814 (.sub (.v 4) (.v 5)))) (.mul (-13793195) (.v 6))) (.mul (-1339487) (.sub (.v 7) (.v 5)))) (.mul 2406226 (.v 8))) (.mul 50 (.v 6))) (.mul 250950 (.v 9))) (.mul 1504247 (.v 10))) (.mul (-6471978) (.v 16))) (.mul 1283510 (.v 11))) (.mul 414185 (.v 12))) (.mul 535521 (.v 17))) (.mul 213915 (.v 13))) (.k 0)
private noncomputable def fr249:FQ.R:=.le (.mul (-2) (.k 32)) (.v 17)
private noncomputable def fr250:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fr251:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fr252:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 8)
private noncomputable def fr253:FQ.R:=.le (.k 32) (.v 16)
private noncomputable def fr254:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr255:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17773454 (.sub (.v 0) (.v 1))) (.mul 17773354 (.v 1))) (.mul (-16694470) (.v 2))) (.mul 6571981 (.v 3))) (.mul 7221814 (.sub (.v 4) (.v 5)))) (.mul (-13793195) (.v 6))) (.mul (-1339487) (.sub (.v 7) (.v 5)))) (.mul 2406226 (.v 8))) (.mul 50 (.v 6))) (.mul 250950 (.v 9))) (.mul 1504247 (.v 10))) (.mul (-6471978) (.v 15))) (.mul 1283510 (.v 11))) (.mul 414185 (.v 12))) (.mul 535521 (.v 16))) (.mul 213915 (.v 13))) (.k 0)
private noncomputable def fr256:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17773454 (.sub (.v 0) (.v 1))) (.mul 17773354 (.v 1))) (.mul (-16694470) (.v 2))) (.mul 6571981 (.v 3))) (.mul 7221814 (.sub (.v 4) (.v 5)))) (.mul (-13793195) (.v 6))) (.mul (-1339487) (.sub (.v 7) (.v 5)))) (.mul 2406226 (.v 8))) (.mul 50 (.v 6))) (.mul 250950 (.v 9))) (.mul 1504247 (.v 10))) (.mul (-6471978) (.v 15))) (.mul 1283510 (.v 11))) (.mul 414185 (.v 12))) (.mul 535521 (.v 17))) (.mul 213915 (.v 13))) (.k 0)
private noncomputable def fr257:FQ.R:=.le (.neg (.k 32)) (.v 17)
private noncomputable def fr258:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17773454 (.sub (.v 0) (.v 1))) (.mul 17773354 (.v 1))) (.mul (-16694470) (.v 2))) (.mul 6571981 (.v 3))) (.mul 7221814 (.sub (.v 4) (.v 5)))) (.mul (-13793195) (.v 6))) (.mul (-1339487) (.sub (.v 7) (.v 5)))) (.mul 2406226 (.v 8))) (.mul 50 (.v 6))) (.mul 250950 (.v 9))) (.mul 1504247 (.v 10))) (.mul (-6471978) (.v 14))) (.mul 1283510 (.v 11))) (.mul 414185 (.v 12))) (.mul 535521 (.v 16))) (.mul 213915 (.v 13))) (.k 0)
private noncomputable def fr259:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr260:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr261:FQ.R:=.le (.k 32) (.v 17)
private noncomputable def fr262:FQ.R:=.le (.mul 3 (.k 32)) (.v 15)
private noncomputable def fr263:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr264:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def fr265:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr266:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr267:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr268:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 32))) (.v 17)
private noncomputable def fr269:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 32))) (.v 16)
private noncomputable def fr270:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def fr271:FQ.R:=.le (.v 9) (.k 53)
private noncomputable def fr272:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr273:FQ.R:=.le (.v 2) (.k 21)
private noncomputable def fr274:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 0)
private noncomputable def fr275:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 10))
private noncomputable def fr276:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr277:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr278:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr84,fr85],[1,1]⟩,⟨[fr141,fr142],[1,1]⟩,⟨[fr85,fr84],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr85,fr238,fr239],[2,1,1]⟩,⟨[fr265,fr84,fr266],[1,1,1]⟩,⟨[fr265,fr274,fr275],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr69,fr70,fr71,fr72,fr73],[4,4,4,1,4]⟩,⟨[fr179,fr180,fr181,fr182,fr183,fr184,fr185],[10,12,(-6),1,(-6),2,10]⟩,⟨[fr205,fr31,fr180,fr206,fr207,fr208,fr209],[19,6,8,2,3,3,12]⟩,⟨[fr205,fr2,fr212,fr213,fr57,fr214],[2,1,1,1,(-3),1]⟩,⟨[fr205,fr31,fr180,fr206,fr208,fr207,fr273],[7,6,8,2,3,3,12]⟩,⟨[fr205,fr2,fr212,fr57,fr214,fr213],[2,1,1,(-3),1,1]⟩,⟨[fr277,fr212,fr57,fr214,fr278],[1,1,(-5),1,1]⟩]
private theorem frk2:FQ.allOk 6 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr31,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[fr19,fr98,fr18,fr69,fr153,fr154,fr155,fr156,fr157],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr19,fr98,fr18,fr69,fr153,fr154,fr155,fr156,fr158],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr69,fr70,fr53,fr54,fr232,fr51,fr233,fr76],[93,93,(-10),1,15,98,3,60]⟩]
private theorem frk3:FQ.allOk 8 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr164,fr19,fr98,fr92,fr69,fr165,fr166,fr167,fr168,fr169],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr19,fr92,fr69,fr165,fr166,fr170,fr167,fr168,fr171,fr172],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fr190,fr69,fr52,fr191,fr192,fr193,fr194,fr195,fr196,fr197],[20,42,42,25,50,(-10),15,1,5,2]⟩]
private theorem frk4:FQ.allOk 9 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,5252646,6370846,386385,2521266,249583,2733663,2412688,5417049,2412688,5888249,600,(-5470341),380993,420208]⟩,⟨[fr0,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr15,fr16],[1,5252646,6370846,386385,249583,2733663,2412688,5417049,2412688,5888249,600,(-5470341),380993,2521266,420208]⟩,⟨[fr0,fr1,fr17,fr19,fr31,fr3,fr5,fr6,fr7,fr67,fr9,fr10,fr21,fr15,fr16],[172,903455112,65530796,1863258456,103200,66458220,14637328,243862452,101706652,9430316,780792604,1578700988,(-329553623),433657752,72275776]⟩,⟨[fr0,fr1,fr17,fr41,fr2,fr69,fr25,fr4,fr5,fr74,fr22,fr75,fr48,fr76,fr77],[12,63031752,4571916,47103592,146091360,18918776,23555396,30255192,2994996,(-4635125),5042496,117512240,105015304,93956844,32803956]⟩,⟨[fr0,fr1,fr17,fr2,fr78,fr3,fr4,fr5,fr6,fr74,fr22,fr75,fr48,fr76,fr79],[1,5252646,380993,11787895,5888849,386385,2521266,249583,2733663,104477,420208,13717986,16603074,7829737,5888249]⟩,⟨[fr0,fr1,fr17,fr2,fr78,fr3,fr4,fr5,fr6,fr74,fr22,fr75,fr48,fr76,fr81],[4,21010584,1523972,70704576,2400,1545540,10085064,998332,10934652,(-5470341),1680832,54871944,66412296,31318948,23552996]⟩,⟨[fr0,fr1,fr17,fr41,fr19,fr69,fr25,fr4,fr5,fr6,fr28,fr74,fr22,fr76,fr82],[4,21010584,1523972,44812944,53395392,25891632,27437172,10085064,998332,10934652,10059000,8247645,1680832,31318948,58756120]⟩,⟨[fr0,fr1,fr17,fr2,fr3,fr4,fr5,fr6,fr74,fr22,fr89,fr90,fr76,fr91,fr92],[4,21010584,1523972,70706976,1545540,10085064,998332,10934652,8247645,1680832,66412296,27437172,31318948,54871944,58756120]⟩,⟨[fr0,fr1,fr17,fr2,fr3,fr4,fr5,fr6,fr11,fr74,fr22,fr89,fr76,fr91,fr93],[4,21010584,1523972,47151580,1545540,10085064,998332,10934652,23555396,8247645,1680832,(-12017444),31318948,54871944,31318948]⟩,⟨[fr0,fr1,fr17,fr41,fr2,fr3,fr5,fr27,fr86,fr28,fr11,fr94,fr74,fr15,fr16],[4,21010584,1523972,16671152,54033424,1545540,998332,10934652,9449644,38200792,14105752,31318948,8247645,10085064,1680832]⟩,⟨[fr0,fr1,fr17,fr41,fr2,fr3,fr4,fr5,fr27,fr86,fr28,fr11,fr94,fr95,fr96],[4,21010584,1523972,16671152,54033424,1545540,10085064,998332,10934652,9449644,38200792,14105752,31318948,8247645,1680832]⟩]
private theorem frk5:FQ.allOk 14 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr0,fr1,fr17,fr18,fr19,fr3,fr4,fr5,fr7,fr9,fr10,fr20,fr21,fr22,fr23,fr24],[516,2710365336,196592388,3815708850,12373326568,199374660,1300973256,50419822,3128061352,3192277792,7277978584,423933250,(-1553617889),216827328,32108220,78365006]⟩,⟨[fr0,fr1,fr17,fr18,fr19,fr25,fr4,fr26,fr5,fr27,fr28,fr21,fr22,fr23,fr29,fr30],[4,21010584,1523972,603017428,581226992,1545540,10085064,199673460,998332,15659474,641457128,(-91589085),1680832,16432244,4724822,216105704]⟩,⟨[fr0,fr1,fr17,fr18,fr19,fr31,fr3,fr4,fr26,fr27,fr10,fr21,fr22,fr23,fr29,fr32],[84,441222264,32003412,96589664,777456552,227186840,32456340,211786344,99219046,328848954,1190882244,(-230926249),35297472,5605814,99221262,10482486]⟩,⟨[fr0,fr1,fr17,fr19,fr3,fr4,fr26,fr6,fr7,fr28,fr9,fr10,fr21,fr22,fr23,fr33],[212,1113560952,80770516,1893426968,81913620,534508392,764993902,579536556,1545184092,81229352,1602544168,1063480484,(-611877929),89084096,28680038,26455798]⟩,⟨[fr0,fr1,fr17,fr19,fr31,fr3,fr4,fr6,fr27,fr9,fr10,fr21,fr22,fr23,fr34,fr35],[84,441222264,32003412,793926944,53305633,32456340,211786344,124269468,105358224,223490730,870801850,(-230926249),35297472,5605814,160040197,10482486]⟩,⟨[fr0,fr1,fr17,fr3,fr4,fr26,fr6,fr36,fr27,fr28,fr9,fr10,fr21,fr22,fr23,fr37],[212,1113560952,80770516,81913620,534508392,2062825502,507744148,265351894,71792408,1394035932,758159714,304748164,(-661794529),89084096,53638338,26455798]⟩,⟨[fr0,fr1,fr17,fr3,fr4,fr26,fr6,fr36,fr27,fr28,fr9,fr10,fr21,fr22,fr23,fr38],[212,1113560952,80770516,81913620,534508392,1813242502,340523538,462522464,239013018,1029644752,590939104,654164364,(-631844569),89084096,38663358,26455798]⟩,⟨[fr0,fr1,fr17,fr18,fr19,fr31,fr3,fr4,fr5,fr39,fr9,fr10,fr20,fr21,fr22,fr24],[516,2710365336,196592388,2251678174,9245265216,1564030676,199374660,1300973256,18311602,32108220,1628247116,7277978584,423933250,(-1553617889),216827328,78365006]⟩,⟨[fr0,fr1,fr17,fr18,fr19,fr3,fr4,fr7,fr28,fr9,fr10,fr20,fr21,fr22,fr40,fr24],[36,189095256,13715748,334990142,910489710,13909860,90765576,156844032,83076102,192020652,520541484,44924940,(-115637269),15127488,1172554,5467326]⟩,⟨[fr0,fr1,fr17,fr41,fr2,fr3,fr4,fr26,fr6,fr7,fr28,fr9,fr21,fr22,fr40,fr30],[6,31515876,2285958,12197084,37454022,2318310,15127596,57795564,16401978,17028462,35611560,32003442,(-29518835),2521248,499166,65283054]⟩,⟨[fr0,fr1,fr17,fr18,fr2,fr19,fr31,fr3,fr4,fr26,fr27,fr10,fr21,fr22,fr29,fr32],[4,21010584,1523972,1129242,11211628,30615096,11352308,1545540,10085064,4991660,15659474,53505356,(-10462601),1680832,4724822,499166]⟩,⟨[fr0,fr1,fr17,fr41,fr2,fr3,fr4,fr26,fr6,fr7,fr8,fr9,fr10,fr21,fr22,fr33],[4,21010584,1523972,7485090,9510072,1545540,10085064,14974980,10934652,19634072,11684876,19634072,13572076,(-10462601),1680832,499166]⟩,⟨[fr0,fr1,fr17,fr19,fr42,fr3,fr4,fr6,fr27,fr8,fr9,fr10,fr21,fr22,fr34,fr35],[4,21010584,1523972,15926276,4800,1545540,10085064,3512702,7421950,11206828,2634110,38535176,(-10462601),1680832,7485090,499166]⟩,⟨[fr0,fr1,fr17,fr19,fr3,fr4,fr27,fr28,fr10,fr21,fr22,fr40,fr29,fr37,fr50,fr51],[13076,68683599096,4981864468,93027846516,5052370260,32968074216,51190820506,33714183412,138207729364,(-32793450449),5494639808,1255490048,15445443118,235404384,973731604,60008851892]⟩,⟨[fr0,fr1,fr17,fr19,fr3,fr4,fr26,fr27,fr10,fr21,fr22,fr29,fr37,fr61,fr62,fr63],[856,4496264976,326130008,9269449528,330745560,2158203696,3375705556,3351127436,11740840436,(-2854555697),359698048,1011111908,351116,212940816,3347616276,6721052652]⟩,⟨[fr0,fr1,fr17,fr19,fr3,fr4,fr27,fr28,fr10,fr21,fr22,fr40,fr29,fr62,fr64,fr65],[240,1260635040,91438320,1383723288,92732400,605103840,939568440,902982752,2232739148,(-376515567),100849920,31318948,283489320,469784220,34056924,1059721492]⟩,⟨[fr0,fr1,fr17,fr2,fr19,fr3,fr4,fr26,fr6,fr7,fr9,fr10,fr21,fr22,fr62,fr66],[4,21010584,1523972,47150380,43331592,1545540,10085064,1200,10934652,31314148,31316548,23555396,(-5470941),1680832,1200,998332]⟩,⟨[fr0,fr1,fr17,fr2,fr3,fr4,fr26,fr6,fr7,fr8,fr9,fr10,fr21,fr22,fr38,fr60],[4,21010584,1523972,5767527,1545540,10085064,21215755,10934652,47085802,19169966,29617392,3588756,(-10462601),1680832,499166,13725865]⟩,⟨[fr0,fr1,fr17,fr19,fr3,fr4,fr26,fr27,fr28,fr10,fr21,fr22,fr29,fr38,fr62,fr63],[8,42021168,3047944,28436320,3091080,20170128,91218868,31318948,48243544,56508684,(-33257995),3361664,9449644,998332,21335628,49331172]⟩,⟨[fr0,fr1,fr17,fr41,fr3,fr4,fr27,fr28,fr10,fr21,fr22,fr40,fr29,fr62,fr64,fr65],[240,1260635040,91438320,922482192,92732400,605103840,939568440,441741656,1771498052,(-261205293),100849920,31318948,283489320,469784220,34056924,1520962588]⟩,⟨[fr0,fr1,fr17,fr18,fr19,fr3,fr4,fr39,fr27,fr67,fr28,fr9,fr10,fr20,fr68,fr16],[56,294148176,21335608,308572219,926993526,21637560,141190896,1677917,54695280,4099577,293437366,189134818,592529334,1677917,120944778,23531648]⟩,⟨[fr0,fr1,fr17,fr41,fr2,fr69,fr25,fr4,fr5,fr6,fr74,fr22,fr48,fr76,fr83,fr34],[12,63031752,4571916,164615832,146091360,18918776,23555396,30255192,2994996,32803956,54120995,5042496,105015304,93956844,235024480,117512240]⟩,⟨[fr0,fr1,fr17,fr41,fr2,fr69,fr25,fr4,fr6,fr74,fr22,fr48,fr76,fr83,fr34,fr37],[4,21010584,1523972,52376114,17748828,9634032,11179572,10085064,10934652,21368105,1680832,21694008,31318948,104963680,32515200,499166]⟩,⟨[fr0,fr1,fr17,fr41,fr2,fr69,fr25,fr4,fr6,fr74,fr22,fr48,fr76,fr83,fr34,fr38],[6,31515876,2285958,78564171,19135752,16946878,19265188,15127596,16401978,32676115,2521248,22557692,46978422,154949690,51268630,748749]⟩,⟨[fr0,fr1,fr17,fr41,fr2,fr3,fr4,fr5,fr86,fr74,fr22,fr75,fr48,fr87,fr88,fr24],[6,31515876,2285958,48997809,16054110,2318310,15127596,586277,90006354,5182967,2521248,28754002,99618444,52140142,4556105,911221]⟩,⟨[fr97,fr17,fr2,fr98,fr69,fr25,fr4,fr5,fr6,fr27,fr86,fr99,fr100,fr101,fr96,fr102],[1,380993,18858077,12400674,31523,417908,2521266,249583,1136357,1597306,4635125,5252646,13920899,2530768,420208,8247645]⟩,⟨[fr97,fr17,fr2,fr98,fr69,fr25,fr4,fr5,fr27,fr109,fr99,fr100,fr101,fr110,fr16,fr102],[12,4571916,105245492,46297156,18918776,23555396,30255192,2994996,32803956,28348932,63031752,204131788,30369216,4635125,5042496,117512240]⟩,⟨[fr97,fr2,fr69,fr25,fr4,fr5,fr27,fr109,fr99,fr100,fr101,fr112,fr113,fr114,fr13,fr16],[12,222757732,18918776,23555396,30255192,2994996,32803956,28348932,63031752,40322392,76666372,71215084,46297156,(-4635125),4571916,5042496]⟩,⟨[fr97,fr1,fr18,fr2,fr131,fr69,fr25,fr4,fr5,fr6,fr132,fr118,fr133,fr134,fr135,fr136],[30,157579380,75923040,247782345,9013083,29270774,40862324,75637980,7487490,82009890,117446055,(-46351250),167321462,234811110,11429790,12606240]⟩,⟨[fr97,fr1,fr17,fr18,fr2,fr69,fr25,fr4,fr5,fr6,fr134,fr175,fr120,fr48,fr76,fr178],[12,63031752,4571916,147881456,146091360,18918776,23555396,30255192,2994996,32803956,93924444,(-4635125),5042496,105015304,93956844,117512240]⟩,⟨[fr224,fr1,fr2,fr19,fr25,fr4,fr5,fr6,fr7,fr9,fr10,fr11,fr12,fr13,fr42,fr14],[1,2406226,9861986,10893120,100,1283510,250950,1504247,5882527,5882427,7910768,400,(-6571381),414185,535521,213915]⟩,⟨[fr224,fr1,fr2,fr19,fr25,fr5,fr6,fr7,fr9,fr10,fr11,fr12,fr13,fr42,fr15,fr16],[1,2406226,9861986,10893120,100,250950,1504247,5882527,5882427,7910768,400,(-6571381),414185,535521,1283510,213915]⟩]
private theorem frk6:FQ.allOk 15 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr224,fr1,fr17,fr234,fr2,fr3,fr4,fr36,fr27,fr28,fr10,fr21,fr22,fr29,fr229,fr66],[4,9624904,1656740,2142084,42933680,400,5134040,23529308,11764654,3486136,31645872,(-6571981),855660,5747666,3488536,1003800]⟩,⟨[fr224,fr1,fr17,fr234,fr41,fr2,fr3,fr4,fr27,fr28,fr10,fr21,fr22,fr29,fr237,fr236],[4,9624904,1656740,2142084,20040772,42933680,400,5134040,11764654,3486136,31645872,(-6571981),855660,5747666,1003800,23529308]⟩,⟨[fr224,fr1,fr17,fr234,fr41,fr2,fr3,fr4,fr6,fr7,fr9,fr10,fr21,fr22,fr65,fr66],[4,9624904,1656740,2142084,21783840,61233784,400,5134040,6016988,23529308,23529308,9859632,(-1125421),855660,21786240,1003800]⟩,⟨[fr224,fr1,fr17,fr41,fr2,fr69,fr25,fr4,fr5,fr74,fr240,fr22,fr75,fr48,fr76,fr241],[4,9624904,1656740,21094848,39447944,10548224,10548624,5134040,1003800,(-1297669),2142084,855660,34077932,24583384,11495332,6016988]⟩,⟨[fr224,fr1,fr17,fr2,fr78,fr3,fr4,fr5,fr6,fr74,fr240,fr22,fr75,fr48,fr76,fr79],[4,9624904,1656740,39447544,31645872,400,5134040,1003800,6016988,1339487,2142084,855660,55172780,66777880,23529308,31643472]⟩,⟨[fr224,fr1,fr17,fr2,fr69,fr25,fr4,fr5,fr6,fr74,fr240,fr22,fr75,fr48,fr76,fr79],[4,9624904,1656740,39447944,10548224,10548624,5134040,1003800,6016988,(-1297669),2142084,855660,55172780,24583384,23529308,21094848]⟩,⟨[fr224,fr1,fr17,fr19,fr69,fr25,fr4,fr5,fr6,fr28,fr74,fr240,fr22,fr76,fr243,fr80],[3,7218678,1242555,117562771,31566349,31566649,3850530,752850,4512741,41379585,(-6887047),1606563,641745,17646981,70965543,49213630]⟩,⟨[fr224,fr1,fr17,fr41,fr2,fr3,fr4,fr5,fr6,fr74,fr240,fr22,fr75,fr48,fr76,fr244],[4,9624904,1656740,31643472,71093416,400,5134040,1003800,6016988,1339487,2142084,855660,23529308,66777880,23529308,31645872]⟩,⟨[fr224,fr1,fr17,fr41,fr2,fr3,fr4,fr5,fr86,fr74,fr240,fr22,fr75,fr48,fr87,fr241],[4,9624904,1656740,31643472,39447544,400,5134040,1003800,31645872,1339487,2142084,855660,23529308,66777880,20150540,6016988]⟩,⟨[fr224,fr1,fr17,fr2,fr3,fr4,fr5,fr6,fr74,fr240,fr22,fr89,fr90,fr76,fr91,fr92],[2,4812452,828370,35546708,200,2567020,501900,3008494,3610907,1071042,427830,33388940,13793795,11764654,27586390,25558449]⟩,⟨[fr224,fr1,fr17,fr2,fr3,fr4,fr5,fr6,fr11,fr74,fr240,fr22,fr89,fr76,fr91,fr93],[2,4812452,828370,19723772,200,2567020,501900,3008494,15822936,3610907,1071042,427830,(-10021586),11764654,27586390,11764654]⟩,⟨[fr224,fr1,fr17,fr234,fr2,fr69,fr25,fr5,fr27,fr86,fr28,fr11,fr74,fr15,fr16,fr75],[4,9624904,1656740,2142084,69369192,1721824,1722224,1003800,6016988,11495332,29921248,14983868,908931,5134040,855660,25251532]⟩,⟨[fr224,fr1,fr17,fr234,fr41,fr2,fr25,fr4,fr5,fr27,fr86,fr28,fr11,fr94,fr95,fr96],[2,4812452,828370,1071042,14347590,21197918,200,2567020,501900,3008494,5747666,13238800,10074670,11764854,3610907,427830]⟩]
private theorem frk7:FQ.allOk 15 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr17,fr2,fr31,fr3,fr4,fr6,fr36,fr7,fr43,fr9,fr21,fr22,fr40,fr37,fr44],[300,1575793800,114297900,3634731840,2790696205,115915500,756379800,820098900,1445740655,2632001100,2563362930,2490461100,(-768708665),126062400,3197282,32641527,2563362930]⟩,⟨[fr0,fr1,fr17,fr3,fr4,fr45,fr36,fr27,fr46,fr21,fr22,fr40,fr29,fr37,fr47,fr48,fr49],[300,1575793800,114297900,115915500,756379800,535684455,3936201755,1174460550,2563362930,(-768708665),126062400,3197282,354361650,32641527,535684455,4980922200,3407398565]⟩,⟨[fr0,fr1,fr17,fr2,fr3,fr4,fr6,fr45,fr36,fr7,fr9,fr21,fr22,fr40,fr37,fr47,fr60],[600,3151587600,228595800,1688071270,231831000,1512759600,1640197800,2790696205,2891481310,5264002200,4980922200,(-1537417330),252124800,6394564,65283054,2790696205,5126725860]⟩,⟨[fr0,fr1,fr17,fr41,fr2,fr3,fr4,fr5,fr6,fr43,fr74,fr22,fr48,fr76,fr30,fr44,fr80],[2,10505292,761986,27435972,35353488,772770,5042532,499166,5467326,11777698,(-5679895),840416,33206148,15659474,11777698,11777698,39214870]⟩,⟨[fr103,fr17,fr18,fr2,fr19,fr42,fr69,fr25,fr4,fr5,fr6,fr104,fr105,fr106,fr107,fr96,fr108],[12,4571916,30369216,75584016,20313436,39188396,42421224,47057844,30255192,2994996,32803956,31318948,63031752,110121996,7116099,5042496,70507344]⟩,⟨[fr103,fr17,fr18,fr2,fr19,fr42,fr69,fr25,fr4,fr5,fr6,fr104,fr105,fr106,fr111,fr16,fr108],[12,4571916,30369216,75584016,20313436,39188396,42421224,47057844,30255192,2994996,32803956,31318948,63031752,110121996,7116099,5042496,70507344]⟩,⟨[fr103,fr17,fr2,fr98,fr3,fr4,fr39,fr27,fr109,fr104,fr105,fr101,fr115,fr113,fr116,fr117,fr16],[4,1523972,98718000,30809856,1545540,10085064,998332,10934652,6454648,998332,21010584,28149460,10297564,17028056,35535380,7467605,1680832]⟩,⟨[fr97,fr1,fr2,fr98,fr69,fr25,fr4,fr5,fr27,fr109,fr100,fr101,fr118,fr13,fr122,fr120,fr123],[3,15757938,26311373,11574289,4729694,5888849,7563798,748749,8200989,7087233,35275009,7592304,(-4635125),1142979,14689030,1260624,14689030]⟩,⟨[fr97,fr1,fr2,fr98,fr69,fr25,fr4,fr5,fr27,fr109,fr100,fr101,fr118,fr127,fr125,fr126,fr123],[3,15757938,26311373,11574289,4729694,5888849,7563798,748749,8200989,7087233,35275009,7592304,(-4635125),14689030,1142979,1260624,14689030]⟩,⟨[fr97,fr1,fr2,fr98,fr69,fr25,fr4,fr5,fr27,fr109,fr100,fr101,fr118,fr130,fr125,fr129,fr123],[3,15757938,26311373,11574289,4729694,5888849,7563798,748749,8200989,7087233,35275009,7592304,(-4635125),14689030,1142979,1260624,14689030]⟩,⟨[fr97,fr18,fr2,fr69,fr25,fr4,fr5,fr6,fr27,fr132,fr118,fr133,fr143,fr144,fr145,fr123,fr146],[6,15184608,40543386,9459388,11777698,15127596,1497498,10758153,5643825,17845386,(-9270250),26253826,2285958,13867470,2521248,7328454,(-31515876)]⟩,⟨[fr97,fr2,fr98,fr69,fr25,fr4,fr5,fr27,fr109,fr101,fr118,fr143,fr145,fr123,fr147,fr148,fr149],[3,26311373,11574289,4729694,5888849,7563798,748749,8200989,7087233,7592304,(-4635125),1142979,1260624,14689030,(-1681089),5252646,11024803]⟩,⟨[fr97,fr18,fr2,fr131,fr69,fr25,fr4,fr5,fr6,fr132,fr118,fr133,fr145,fr147,fr148,fr150,fr151],[30,75923040,247782345,9013083,29270774,40862324,75637980,7487490,82009890,117446055,(-46351250),167321462,12606240,(-16810890),52526460,11429790,25212480]⟩,⟨[fr97,fr18,fr2,fr69,fr25,fr4,fr5,fr6,fr27,fr132,fr99,fr118,fr133,fr143,fr145,fr123,fr152],[6,15184608,40543386,9459388,11777698,15127596,1497498,10758153,5643825,17845386,17648406,(-9270250),26253826,2285958,2521248,7328454,13867470]⟩,⟨[fr103,fr1,fr19,fr42,fr69,fr25,fr4,fr5,fr6,fr104,fr106,fr101,fr159,fr160,fr114,fr13,fr16],[12,63031752,191953628,56847268,77738968,82375588,30255192,2994996,32803956,31318948,82407988,30369216,88294360,(-88166216),24774971,4571916,5042496]⟩,⟨[fr103,fr1,fr17,fr18,fr2,fr19,fr42,fr69,fr25,fr4,fr5,fr6,fr104,fr106,fr160,fr161,fr126],[12,63031752,4571916,30369216,75584016,20313436,39188396,42421224,47057844,30255192,2994996,32803956,31318948,47090244,(-70507344),7116099,5042496]⟩,⟨[fr103,fr1,fr18,fr2,fr19,fr42,fr69,fr25,fr4,fr5,fr6,fr104,fr106,fr160,fr162,fr13,fr163],[12,63031752,30369216,75584016,20313436,39188396,42421224,47057844,30255192,2994996,32803956,31318948,47090244,(-70507344),7116099,4571916,5042496]⟩,⟨[fr103,fr1,fr17,fr2,fr69,fr4,fr5,fr6,fr173,fr160,fr174,fr175,fr120,fr176,fr48,fr76,fr177],[2,10505292,761986,12570862,11004928,5042532,499166,5467326,5888849,(-5888849),3876376,208954,840416,20721010,9650752,15659474,10950385]⟩,⟨[fr103,fr1,fr17,fr18,fr2,fr69,fr25,fr4,fr5,fr164,fr106,fr160,fr175,fr120,fr48,fr77,fr88],[4,21010584,1523972,10123072,25194672,14140408,15685948,10085064,998332,31318948,15696748,(-23502448),2372033,1680832,3668504,10934652,23502448]⟩,⟨[fr103,fr1,fr17,fr2,fr3,fr4,fr6,fr39,fr101,fr160,fr174,fr175,fr120,fr89,fr186,fr76,fr178],[4,21010584,1523972,149276468,1545540,10085064,10934652,998332,109517784,35535380,102378908,(-7467605),1680832,(-43105488),34537048,31318948,98396380]⟩,⟨[fr103,fr1,fr18,fr2,fr3,fr4,fr39,fr104,fr101,fr187,fr160,fr188,fr174,fr189,fr13,fr16,fr24],[36,189095256,60915800,147376902,13909860,90765576,3517662,75732424,247189840,186143700,513552968,68697100,564304468,(-110947053),13715748,15127488,5467326]⟩,⟨[fr103,fr1,fr41,fr19,fr42,fr3,fr4,fr27,fr106,fr187,fr188,fr189,fr13,fr16,fr29,fr198,fr199],[12,63031752,182098028,83427864,141454740,4636620,30255192,46978422,94681876,47151580,70666188,(-16412823),4571916,5042496,14174466,259618824,2994996]⟩,⟨[fr103,fr1,fr3,fr4,fr27,fr101,fr160,fr174,fr189,fr13,fr16,fr29,fr200,fr201,fr202,fr48,fr203],[124,651328104,47911740,312636984,485443694,163212660,1766971088,4504494764,(-730344151),47243132,52105792,146469482,1206226108,56074498,1055623536,1895568516,81200704]⟩,⟨[fr103,fr1,fr18,fr2,fr3,fr4,fr27,fr160,fr174,fr189,fr13,fr16,fr29,fr200,fr202,fr48,fr204],[4,21010584,41442020,70706976,1545540,10085064,15659474,11777698,54863544,(-5470941),1523972,1680832,4724822,11777698,43096646,66412296,998332]⟩,⟨[fr103,fr1,fr2,fr3,fr4,fr6,fr101,fr160,fr174,fr189,fr13,fr16,fr201,fr202,fr89,fr186,fr76],[4,21010584,158261456,1545540,10085064,10934652,108519452,43522036,118352220,(-10462601),1523972,1680832,499166,98396380,(-42107156),38530376,31318948]⟩,⟨[fr103,fr1,fr2,fr3,fr4,fr27,fr187,fr160,fr174,fr189,fr13,fr16,fr29,fr210,fr211,fr48,fr202],[36,189095256,226951124,13909860,90765576,140935266,175491048,481548204,542905548,(-94163409),13715748,15127488,42523398,63023236,4492494,750583780,102170772]⟩,⟨[fr103,fr1,fr18,fr19,fr3,fr4,fr27,fr101,fr187,fr160,fr174,fr189,fr13,fr16,fr29,fr215,fr216],[4,21010584,40377376,4980612,1545540,10085064,15659474,71392908,40378304,104790944,79376820,(-15454261),1523972,1680832,4724822,21335628,998332]⟩,⟨[fr103,fr1,fr17,fr18,fr2,fr19,fr3,fr4,fr39,fr27,fr104,fr187,fr160,fr188,fr174,fr217,fr16],[12,63031752,4571916,48028620,6215264,86483012,4636620,30255192,2994996,32803956,9449644,14664408,37538576,69067564,110343964,22402815,5042496]⟩,⟨[fr103,fr1,fr17,fr18,fr2,fr19,fr3,fr4,fr39,fr27,fr104,fr187,fr160,fr188,fr174,fr16,fr218],[12,63031752,4571916,48028620,6215264,86483012,4636620,30255192,2994996,32803956,9449644,14664408,37538576,69067564,110343964,5042496,22402815]⟩,⟨[fr103,fr17,fr18,fr2,fr42,fr69,fr25,fr4,fr5,fr6,fr104,fr187,fr160,fr188,fr219,fr220,fr22],[24,9143832,75304923,174554069,54990755,56378052,65651292,60510384,5989992,65607912,62637896,14566491,(-73929178),18307678,(-144338936),(-126063504),10084992]⟩,⟨[fr103,fr17,fr18,fr2,fr42,fr69,fr25,fr4,fr5,fr6,fr104,fr187,fr160,fr188,fr221,fr222,fr22],[24,9143832,75304923,174554069,54990755,56378052,65651292,60510384,5989992,65607912,62637896,14566491,(-73929178),18307678,(-102317768),42021168,10084992]⟩,⟨[fr103,fr17,fr18,fr2,fr19,fr42,fr69,fr25,fr4,fr5,fr6,fr104,fr160,fr188,fr223,fr152,fr22],[6,2285958,15184608,47280140,29132982,10106066,14094513,16412823,15127596,1497498,16401978,15659474,(-25765540),11860165,4568858,31515876,2521248]⟩]
private theorem frk8:FQ.allOk 16 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr225,fr1,fr17,fr226,fr19,fr3,fr4,fr5,fr7,fr9,fr10,fr20,fr227,fr21,fr22,fr23,fr24],[1548,3724837848,641158380,828986508,15218003228,154800,1986873480,259105358,7114116752,7463153264,13067368130,821344466,7393028994,(-4186045579),331140420,174518256,129365242]⟩,⟨[fr225,fr1,fr17,fr226,fr19,fr98,fr25,fr4,fr26,fr5,fr27,fr28,fr21,fr22,fr23,fr29,fr30],[4,9624904,1656740,2142084,387899644,411267998,400,5134040,161058066,1003800,11764654,43407926,(-73307219),855660,11764854,5747666,172822920]⟩,⟨[fr225,fr1,fr17,fr226,fr18,fr19,fr3,fr4,fr26,fr27,fr9,fr10,fr21,fr22,fr23,fr29,fr32],[84,202122984,34791540,44983764,281756992,1158927520,8400,107814840,103743628,177849010,69208724,1316821776,(-246721345),17968860,1655372,51492262,10539900]⟩,⟨[fr225,fr1,fr17,fr226,fr19,fr3,fr4,fr26,fr6,fr7,fr28,fr9,fr10,fr21,fr22,fr23,fr33],[212,510119912,87807220,113530452,1832070336,21200,272104120,777146156,318900364,1163553948,169260016,1205303636,1395715344,(-656071681),45349980,20874844,26600700]⟩,⟨[fr225,fr1,fr17,fr226,fr18,fr19,fr3,fr4,fr6,fr27,fr9,fr10,fr21,fr22,fr23,fr34,fr35],[84,202122984,34791540,44983764,15776434,837764404,8400,107814840,379552,125977196,121080538,998969404,(-246721345),17968860,1655372,158926186,10539900]⟩,⟨[fr225,fr1,fr17,fr226,fr3,fr4,fr26,fr6,fr36,fr27,fr28,fr9,fr10,fr21,fr22,fr23,fr37],[212,510119912,87807220,113530452,21200,272104120,2082086156,87531670,230941668,231368694,1489257016,392157968,632827344,(-706261681),45349980,45969844,26600700]⟩,⟨[fr225,fr1,fr17,fr226,fr3,fr4,fr26,fr36,fr27,fr28,fr9,fr10,fr21,fr22,fr23,fr29,fr38],[212,510119912,87807220,113530452,21200,272104120,1831136156,429192168,399505194,1122870016,224021468,984157344,(-676147681),45349980,30912844,80604830,26600700]⟩,⟨[fr225,fr1,fr17,fr226,fr19,fr3,fr4,fr5,fr39,fr7,fr9,fr10,fr20,fr227,fr21,fr22,fr24],[1548,3724837848,641158380,828986508,15218003228,154800,1986873480,84587102,174518256,7114116752,7463153264,13067368130,821344466,7393028994,(-4186045579),331140420,129365242]⟩,⟨[fr225,fr1,fr17,fr226,fr19,fr3,fr4,fr7,fr28,fr9,fr10,fr20,fr227,fr21,fr22,fr40,fr24],[108,259872408,44731980,57836268,627437230,10800,138619080,183494136,398378250,364265316,651765554,135513000,834718270,(-327955367),23102820,6025706,9025482]⟩,⟨[fr225,fr1,fr17,fr226,fr41,fr2,fr3,fr4,fr26,fr6,fr7,fr28,fr9,fr21,fr22,fr40,fr30],[4,9624904,1656740,2142084,213208,33068008,400,5134040,46702872,6016988,3453308,39795264,13491308,(-22848449),855660,334600,51721872]⟩,⟨[fr225,fr1,fr17,fr226,fr18,fr2,fr19,fr3,fr4,fr26,fr27,fr9,fr10,fr21,fr22,fr29,fr32],[4,9624904,1656740,2142084,12549900,3310744,53610480,400,5134040,5019000,8311346,3453308,61759872,(-11590981),855660,2294358,501900]⟩,⟨[fr225,fr1,fr17,fr226,fr2,fr3,fr4,fr26,fr6,fr36,fr27,fr28,fr9,fr10,fr21,fr22,fr33],[4,9624904,1656740,2142084,20874844,400,5134040,15057000,2270352,15511290,3746636,7526100,8018018,21607872,(-11590981),855660,501900]⟩,⟨[fr225,fr1,fr17,fr226,fr18,fr2,fr19,fr3,fr4,fr6,fr27,fr9,fr10,fr21,fr22,fr34,fr35],[4,9624904,1656740,2142084,2400,3310744,38553480,400,5134040,215142,5801846,5962808,46702872,(-11590981),855660,7528500,501900]⟩,⟨[fr225,fr1,fr17,fr226,fr31,fr3,fr4,fr36,fr27,fr21,fr22,fr40,fr29,fr37,fr50,fr48,fr81],[3228,7767297528,1336989180,1728661788,11910083980,322800,4143170280,41147496200,9494075778,(-12057463187),690517620,568747328,4638366462,106640124,1109455632,53889749160,53264650944]⟩,⟨[fr225,fr1,fr17,fr226,fr98,fr3,fr4,fr26,fr27,fr21,fr22,fr29,fr37,fr50,fr48,fr82,fr228],[16,38499616,6626960,8568336,52194934,1600,20536160,220700720,47058616,(-53875514),3422640,22990664,2758759,1502318,214916586,38942052,206897325]⟩,⟨[fr225,fr1,fr17,fr226,fr19,fr3,fr4,fr27,fr28,fr10,fr21,fr22,fr40,fr29,fr37,fr50,fr229],[540,1299362040,223659900,289181340,17462674158,54000,693095400,1588228290,8756872398,8860407780,(-2004859565),115514100,94117232,775934910,17646981,182132658,10727775943]⟩,⟨[fr225,fr1,fr17,fr226,fr3,fr4,fr26,fr27,fr10,fr21,fr22,fr40,fr29,fr37,fr61,fr62,fr228],[10500,25265373000,4348942500,5622970500,1050000,13476855000,43060200360,30882216750,87645967500,(-25246922555),2246107500,437903234,15087623250,361644009,597977280,20697228150,53184843785]⟩,⟨[fr225,fr1,fr17,fr226,fr19,fr3,fr4,fr27,fr28,fr10,fr21,fr22,fr40,fr29,fr37,fr229,fr82],[36,86624136,14910660,19278756,639366396,3600,46206360,105881886,166910076,536728620,(-90934829),7700940,2676800,51728994,501900,222977176,121421772]⟩,⟨[fr225,fr1,fr17,fr226,fr3,fr4,fr26,fr36,fr27,fr28,fr9,fr10,fr21,fr22,fr29,fr38,fr63],[8,19249808,3313480,4284168,800,10268080,70266000,26403002,22949694,24291356,579614,54052588,(-30910173),1711320,10915718,1003800,30912844]⟩,⟨[fr225,fr1,fr17,fr226,fr19,fr3,fr4,fr6,fr7,fr9,fr21,fr22,fr40,fr38,fr65,fr235,fr60],[55740,134123037240,23086671900,29849940540,463009301280,5574000,71542847400,83846727780,1065678152100,696779529540,(-80605608295),11923622100,7557651176,6852980776,620325065840,22390962080,366343886680]⟩,⟨[fr225,fr1,fr17,fr226,fr3,fr4,fr6,fr7,fr28,fr9,fr21,fr22,fr40,fr65,fr235,fr62,fr190],[412,991365112,170644220,220634652,41200,528806120,619749764,1113742836,3340860080,1768630780,711272641,88132980,114661096,10139190576,240591888,1719916440,6224777816]⟩,⟨[fr225,fr1,fr17,fr226,fr41,fr2,fr3,fr4,fr27,fr10,fr21,fr22,fr40,fr29,fr38,fr65,fr236],[8,19249808,3313480,4284168,40012555,15682852,800,10268080,23529308,66777880,(-13597246),1711320,585550,11495332,125475,26627864,26982616]⟩,⟨[fr225,fr1,fr17,fr226,fr2,fr19,fr3,fr4,fr6,fr7,fr9,fr21,fr22,fr40,fr38,fr65,fr60],[1940,4668078440,803518900,1038910740,22390962080,19007050080,194000,2490009400,2918239180,39982607500,25697160940,(-2042196845),414995100,62188056,150139416,13073954640,9576938280]⟩,⟨[fr225,fr1,fr17,fr226,fr3,fr4,fr6,fr7,fr28,fr9,fr21,fr22,fr40,fr65,fr62,fr64,fr190],[412,991365112,170644220,220634652,41200,528806120,619749764,1113742836,3340860080,1768630780,711272641,88132980,114661096,10139190576,1719916440,240591888,6224777816]⟩,⟨[fr225,fr1,fr17,fr226,fr19,fr3,fr5,fr6,fr39,fr7,fr9,fr10,fr20,fr227,fr21,fr15,fr16],[172,413870872,71239820,92109612,1794515152,17200,3715856,258730484,39447544,853970068,932865156,1400116840,39447544,355131096,(-361490271),220763720,36793380]⟩,⟨[fr225,fr1,fr17,fr226,fr18,fr19,fr3,fr4,fr39,fr27,fr67,fr28,fr9,fr10,fr20,fr68,fr16],[56,134748656,23194360,29989176,333645797,986790170,5600,71876560,6166179,21141664,2629007,278116586,159337534,662444418,6166179,130630162,11979240]⟩,⟨[fr225,fr1,fr17,fr41,fr2,fr69,fr25,fr4,fr5,fr6,fr74,fr245,fr22,fr48,fr76,fr83,fr34],[4,9624904,1656740,55172780,39447944,10548224,10548624,5134040,1003800,6016988,15741297,2142084,855660,24583384,23529308,68155864,34077932]⟩,⟨[fr225,fr1,fr17,fr41,fr2,fr69,fr25,fr4,fr6,fr74,fr245,fr22,fr48,fr76,fr83,fr34,fr37],[4,9624904,1656740,52663280,8330144,13894224,13894624,5134040,6016988,19087297,2142084,855660,11199384,23529308,94923864,27385932,501900]⟩,⟨[fr225,fr1,fr17,fr41,fr2,fr69,fr25,fr4,fr6,fr74,fr245,fr22,fr48,fr76,fr83,fr34,fr38],[4,9624904,1656740,52663280,3311144,15567224,15567624,5134040,6016988,19505547,2142084,855660,4507384,23529308,93250864,29058932,501900]⟩,⟨[fr225,fr1,fr17,fr41,fr3,fr4,fr86,fr28,fr74,fr245,fr22,fr75,fr48,fr87,fr88,fr24,fr246],[4,9624904,1656740,25920016,400,5134040,91873872,20780456,6358487,2142084,855660,3453308,45997424,54279740,5019000,1003800,12051412]⟩,⟨[fr247,fr17,fr226,fr41,fr2,fr69,fr25,fr4,fr5,fr6,fr7,fr109,fr86,fr99,fr100,fr96,fr102],[1,414185,535521,13793145,2640172,1339387,1339487,1283510,250950,1504247,9347202,11336522,3893007,2406226,10377876,213915,7221814]⟩,⟨[fr247,fr17,fr226,fr41,fr2,fr69,fr25,fr4,fr5,fr6,fr7,fr109,fr99,fr100,fr110,fr16,fr102],[4,1656740,2142084,55172580,5370012,10548224,10548624,5134040,1003800,6016988,1054076,24583384,9624904,51892856,1297669,855660,34077932]⟩]
private theorem frk9:FQ.allOk 16 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr247,fr226,fr41,fr2,fr69,fr25,fr4,fr5,fr6,fr7,fr109,fr99,fr100,fr114,fr13,fr16,fr102],[4,2142084,55172580,5370012,10548224,10548624,5134040,1003800,6016988,1054076,24583384,9624904,51892856,(-1297669),1656740,855660,34077932]⟩,⟨[fr247,fr1,fr19,fr69,fr25,fr4,fr5,fr6,fr7,fr8,fr118,fr134,fr135,fr262,fr136,fr243,fr85],[1,2406226,14948802,7910718,7910818,1283510,250950,1504247,7910818,13793145,(-6571331),6471978,414185,535521,213915,15820986,19752145]⟩,⟨[fr247,fr1,fr41,fr25,fr4,fr5,fr6,fr36,fr118,fr137,fr134,fr135,fr262,fr136,fr48,fr76,fr263],[1,2406226,5273662,100,1283510,250950,1504247,8519483,(-6571781),2637056,6471978,414185,535521,213915,6145846,5882327,9861986]⟩,⟨[fr247,fr1,fr41,fr3,fr4,fr5,fr86,fr118,fr134,fr135,fr262,fr136,fr48,fr243,fr87,fr77,fr264],[1,2406226,13793145,100,1283510,250950,11891027,1339487,6471978,414185,535521,213915,16694470,3979559,6008700,1504247,5882327]⟩,⟨[fr247,fr1,fr41,fr2,fr3,fr4,fr5,fr36,fr27,fr8,fr118,fr134,fr135,fr262,fr136,fr48,fr244],[1,2406226,7910818,14899521,100,1283510,250950,3008494,1504247,2873833,1339487,6471978,414185,535521,213915,16694470,7911468]⟩,⟨[fr247,fr1,fr41,fr2,fr69,fr25,fr4,fr5,fr6,fr118,fr134,fr135,fr262,fr136,fr89,fr76,fr267],[1,2406226,5273662,9861986,2637056,2637156,1283510,250950,1504247,(-1297669),6471978,414185,535521,213915,6145846,5882327,8519483]⟩]
private theorem frk10:FQ.allOk 16 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr103,fr1,fr18,fr2,fr19,fr42,fr69,fr25,fr4,fr5,fr6,fr104,fr106,fr118,fr13,fr119,fr120,fr121],[3,15757938,7592304,18896004,5078359,9797099,10605306,11764461,7563798,748749,8200989,7829737,11772561,7116099,1142979,4406709,1260624,4406709]⟩,⟨[fr103,fr1,fr18,fr2,fr19,fr42,fr69,fr25,fr4,fr5,fr6,fr104,fr106,fr118,fr124,fr125,fr126,fr121],[3,15757938,7592304,18896004,5078359,9797099,10605306,11764461,7563798,748749,8200989,7829737,11772561,7116099,4406709,1142979,1260624,4406709]⟩,⟨[fr103,fr1,fr18,fr2,fr19,fr42,fr69,fr25,fr4,fr5,fr6,fr104,fr106,fr118,fr128,fr125,fr129,fr121],[3,15757938,7592304,18896004,5078359,9797099,10605306,11764461,7563798,748749,8200989,7829737,11772561,7116099,4406709,1142979,1260624,4406709]⟩,⟨[fr103,fr18,fr2,fr42,fr131,fr69,fr25,fr4,fr5,fr6,fr104,fr105,fr137,fr133,fr138,fr139,fr140,fr121],[6,15184608,43731864,13654342,2203643,9687227,12005537,15127596,1497498,16401978,15659474,31515876,5136147,7696117,2285958,43181286,2521248,7328454]⟩,⟨[fr230,fr1,fr17,fr231,fr2,fr19,fr31,fr3,fr4,fr6,fr7,fr43,fr9,fr10,fr21,fr22,fr37,fr44],[4,9624904,1656740,2142084,48481744,38548680,42663900,400,5134040,6016988,78733508,40152000,51131408,1531872,(-11590981),855660,501900,40152000]⟩,⟨[fr230,fr1,fr17,fr231,fr2,fr3,fr4,fr6,fr45,fr36,fr7,fr9,fr10,fr21,fr22,fr37,fr60,fr47],[4,9624904,1656740,2142084,5817844,400,5134040,6016988,21331950,19274340,40184828,31857068,1531872,(-11590981),855660,501900,40152000,21331950]⟩,⟨[fr230,fr1,fr17,fr41,fr2,fr3,fr4,fr5,fr6,fr43,fr74,fr242,fr22,fr48,fr76,fr30,fr44,fr80],[4,9624904,1656740,55172780,71093416,400,5134040,1003800,6016988,31645872,(-14483449),2142084,855660,66777880,23529308,31645872,31645872,86821052]⟩,⟨[fr255,fr231,fr41,fr2,fr69,fr25,fr4,fr5,fr7,fr27,fr104,fr105,fr106,fr113,fr114,fr13,fr16,fr108],[4,2142084,38654208,28912208,14060136,14060536,5134040,1003800,20111876,6016988,10535736,9624904,4808464,16518372,458287,1656740,855660,10535736]⟩,⟨[fr255,fr17,fr231,fr41,fr2,fr98,fr3,fr4,fr39,fr27,fr109,fr104,fr105,fr115,fr113,fr116,fr117,fr16],[4,1656740,2142084,50917680,97265764,57290148,400,5134040,1003800,6016988,8483932,1003800,9624904,16263008,3251100,43691472,8579581,855660]⟩,⟨[fr258,fr1,fr41,fr2,fr25,fr4,fr5,fr6,fr7,fr109,fr100,fr118,fr137,fr13,fr242,fr122,fr120,fr123],[2,4812452,27586290,2685006,200,2567020,501900,3008494,527038,12291692,21133976,(-13143562),5274112,828370,1071042,8519483,427830,8519483]⟩,⟨[fr258,fr1,fr41,fr2,fr25,fr4,fr5,fr6,fr7,fr109,fr100,fr118,fr137,fr127,fr125,fr260,fr126,fr123],[2,4812452,27586290,2685006,200,2567020,501900,3008494,527038,12291692,21133976,(-13143562),5274112,8519483,828370,1071042,427830,8519483]⟩,⟨[fr258,fr1,fr41,fr2,fr25,fr4,fr5,fr6,fr7,fr109,fr100,fr118,fr137,fr130,fr125,fr253,fr129,fr123],[2,4812452,27586290,2685006,200,2567020,501900,3008494,527038,12291692,21133976,(-13143562),5274112,8519483,828370,1071042,427830,8519483]⟩,⟨[fr258,fr41,fr2,fr25,fr4,fr5,fr27,fr109,fr8,fr118,fr137,fr133,fr143,fr269,fr144,fr145,fr123,fr146],[3,33122626,13063933,300,3850530,752850,4512741,364690,8256809,(-19715343),7911168,9036424,1242555,1606563,4333176,641745,4132608,(-7218678)]⟩,⟨[fr258,fr41,fr2,fr98,fr25,fr4,fr5,fr27,fr109,fr118,fr137,fr143,fr269,fr145,fr123,fr147,fr148,fr149],[6,82758870,27687096,19632078,600,7701060,1505700,9025482,17242998,(-39430686),15822336,2485110,3213126,1283490,25558449,(-3853900),4812452,17293233]⟩,⟨[fr258,fr19,fr69,fr25,fr4,fr5,fr6,fr7,fr8,fr118,fr269,fr145,fr147,fr148,fr150,fr151,fr243,fr85],[3,44846406,23732154,23732454,3850530,752850,4512741,23732454,41379435,(-19713993),1606563,641745,(-1926950),2406226,1242555,2890053,47462958,59256435]⟩,⟨[fr258,fr41,fr25,fr4,fr5,fr6,fr36,fr118,fr137,fr269,fr145,fr147,fr148,fr150,fr151,fr48,fr76,fr263],[3,15820986,300,3850530,752850,4512741,25558449,(-19715343),7911168,1606563,641745,(-1926950),2406226,1242555,2890053,18437538,17646981,29585958]⟩,⟨[fr258,fr41,fr3,fr4,fr5,fr86,fr118,fr269,fr145,fr147,fr148,fr150,fr151,fr48,fr243,fr87,fr77,fr264],[3,41379435,300,3850530,752850,35673081,4018461,1606563,641745,(-1926950),2406226,1242555,2890053,50083410,11938677,18026100,4512741,17646981]⟩,⟨[fr258,fr41,fr2,fr3,fr4,fr5,fr36,fr27,fr8,fr118,fr269,fr145,fr147,fr148,fr150,fr151,fr48,fr244],[3,23732454,44698563,300,3850530,752850,9025482,4512741,8621499,4018461,1606563,641745,(-1926950),2406226,1242555,2890053,50083410,23734404]⟩,⟨[fr258,fr41,fr2,fr69,fr25,fr4,fr5,fr6,fr118,fr269,fr145,fr147,fr148,fr150,fr151,fr89,fr76,fr267],[3,15820986,29585958,7911168,7911468,3850530,752850,4512741,(-3893007),1606563,641745,(-1926950),2406226,1242555,2890053,18437538,17646981,25558449]⟩,⟨[fr258,fr41,fr2,fr25,fr4,fr5,fr27,fr109,fr8,fr99,fr118,fr137,fr133,fr143,fr269,fr145,fr123,fr152],[3,33122626,13063933,300,3850530,752850,4512741,364690,8256809,2885502,(-19715343),7911168,9036424,1242555,1606563,641745,4132608,4333176]⟩,⟨[fr255,fr1,fr231,fr41,fr19,fr69,fr25,fr4,fr5,fr27,fr104,fr106,fr173,fr159,fr160,fr114,fr13,fr16],[12,28874712,6426252,114650136,27713484,105004352,3270344,15402120,3011400,18050964,11495332,47062136,50867604,5113292,(-62362936),7353031,4970220,2566980]⟩,⟨[fr255,fr1,fr17,fr231,fr41,fr2,fr19,fr69,fr25,fr4,fr5,fr27,fr104,fr106,fr173,fr160,fr161,fr126],[60,144373560,24851100,32131260,578363972,35793044,97661084,509681884,11238428,77010600,15057000,90254820,57476660,225084096,249224728,(-306701388),31651863,12834900]⟩,⟨[fr255,fr1,fr41,fr2,fr19,fr69,fr25,fr4,fr5,fr27,fr104,fr106,fr173,fr160,fr162,fr13,fr242,fr163],[60,144373560,578363972,35793044,97661084,509681884,11238428,77010600,15057000,90254820,57476660,225084096,249224728,(-306701388),31651863,24851100,32131260,12834900]⟩,⟨[fr255,fr1,fr17,fr41,fr2,fr69,fr4,fr5,fr6,fr106,fr173,fr160,fr175,fr260,fr120,fr76,fr176,fr48],[4,9624904,1656740,39349644,7802072,31645472,5134040,1003800,6016988,5757960,15822936,(-15822936),1339487,2142084,855660,23529308,7706372,3486136]⟩,⟨[fr255,fr1,fr17,fr41,fr2,fr69,fr25,fr4,fr5,fr6,fr106,fr160,fr175,fr260,fr120,fr76,fr89,fr186],[20,48124520,8283700,275862900,95005924,86819052,86821052,25670200,5019000,30084940,75028032,(-102233796),10550621,10710420,4278300,117646540,(-13394808),(-102233796)]⟩,⟨[fr255,fr1,fr17,fr41,fr2,fr19,fr69,fr25,fr4,fr5,fr164,fr106,fr160,fr175,fr260,fr120,fr77,fr88],[20,48124520,8283700,275862900,95005924,13394808,86819052,86821052,25670200,5019000,117646540,75028032,(-102233796),10550621,10710420,4278300,30084940,102233796]⟩,⟨[fr255,fr1,fr231,fr41,fr42,fr3,fr4,fr5,fr39,fr104,fr187,fr160,fr174,fr189,fr13,fr16,fr48,fr24],[4428,10654768728,2371286988,35756548426,3428252126,442800,5683382280,444997908,296163930,7448832112,23173109894,60788633184,57542745376,(-11567958447),1834011180,947215620,66474281048,370044762]⟩,⟨[fr255,fr1,fr231,fr19,fr98,fr3,fr4,fr27,fr160,fr174,fr189,fr13,fr16,fr29,fr200,fr270,fr201,fr271],[20,48124520,10710420,1908699008,1927501328,2000,25670200,58823270,1062920780,2255281120,(-426382345),8283700,4278300,28738330,354311260,315087080,39352244,73685488]⟩,⟨[fr255,fr1,fr231,fr42,fr4,fr27,fr187,fr160,fr174,fr189,fr13,fr16,fr48,fr29,fr270,fr201,fr208,fr85],[36,86624136,19278756,172780100,46206360,105881886,48276364,241358420,522602592,(-104318829),14910660,7700940,376862492,51728994,224138428,4517100,3600,142979804]⟩,⟨[fr255,fr1,fr231,fr41,fr19,fr4,fr27,fr160,fr188,fr174,fr189,fr13,fr16,fr29,fr200,fr199,fr208,fr263],[12,28874712,6426252,173634304,114484312,15402120,35293962,8116564,78704488,93896864,(-19715943),4970220,2566980,17242998,8116564,3011400,1200,134576960]⟩,⟨[fr255,fr1,fr231,fr41,fr19,fr3,fr4,fr27,fr160,fr188,fr174,fr189,fr13,fr16,fr29,fr200,fr199,fr272],[12,28874712,6426252,173634304,114484312,134576960,15402120,35293962,8116564,78704488,93896864,(-19715943),4970220,2566980,17242998,8116564,3011400,134575760]⟩,⟨[fr255,fr1,fr231,fr41,fr2,fr3,fr4,fr27,fr187,fr276,fr174,fr189,fr13,fr16,fr48,fr29,fr211,fr202],[20,48124520,10710420,165331744,16553720,2000,25670200,58823270,8365000,61759872,343019048,(-57954905),8283700,4278300,384079400,28738330,2509500,79026412]⟩]
private theorem frk11:FQ.allOk 17 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr255,fr1,fr231,fr98,fr3,fr4,fr27,fr101,fr187,fr160,fr174,fr189,fr13,fr16,fr48,fr29,fr215,fr216],[12,28874712,6426252,82221944,1200,15402120,35293962,109249672,113837488,316095540,254504864,(-49829943),4970220,2566980,8862024,17242998,40473924,3011400]⟩,⟨[fr255,fr1,fr231,fr41,fr2,fr3,fr4,fr6,fr160,fr188,fr174,fr189,fr13,fr16,fr89,fr186,fr76,fr201],[12,28874712,6426252,165517740,43143796,1200,15402120,18050964,48268564,106897052,174200864,(-34772943),4970220,2566980,(-227254568),33211564,70587924,1505700]⟩,⟨[fr255,fr1,fr17,fr231,fr41,fr98,fr3,fr4,fr39,fr27,fr109,fr104,fr187,fr160,fr188,fr174,fr217,fr16],[36,86624136,14910660,19278756,390504788,57924844,3600,46206360,9034200,54152892,2908968,33516340,97014232,266560556,126662692,378055392,77216229,7700940]⟩,⟨[fr255,fr1,fr17,fr231,fr41,fr3,fr4,fr39,fr27,fr109,fr104,fr101,fr187,fr160,fr188,fr174,fr16,fr218],[36,86624136,14910660,19278756,448429632,3600,46206360,9034200,54152892,2908968,33516340,57924844,97014232,266560556,126662692,378055392,7700940,77216229]⟩,⟨[fr255,fr17,fr231,fr41,fr2,fr69,fr4,fr5,fr6,fr27,fr104,fr187,fr173,fr160,fr188,fr219,fr220,fr22],[42,17395770,22491882,417887354,97171182,276019002,53907420,10539900,1163049,62015325,41009028,23413135,138011601,(-108781224),27028077,(-140453404),(-101061492),8984430]⟩,⟨[fr255,fr17,fr231,fr41,fr2,fr69,fr4,fr5,fr6,fr27,fr104,fr187,fr173,fr160,fr188,fr221,fr222,fr22],[42,17395770,22491882,417887354,97171182,276019002,53907420,10539900,1163049,62015325,41009028,23413135,138011601,(-108781224),27028077,(-106766240),33687164,8984430]⟩,⟨[fr255,fr17,fr231,fr41,fr2,fr69,fr4,fr5,fr7,fr27,fr104,fr187,fr173,fr160,fr188,fr223,fr152,fr22],[42,17395770,22491882,417887354,97171182,276019002,53907420,10539900,2326098,63178374,41009028,23413135,138011601,(-108781224),27028077,39391912,101061492,8984430]⟩]
private theorem frk12:FQ.allOk 17 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr248,fr17,fr249,fr41,fr2,fr19,fr69,fr25,fr4,fr5,fr27,fr104,fr250,fr251,fr252,fr253,fr107,fr96,fr254],[60,24851100,32131260,827588700,285017772,97661084,260457156,260463156,77010600,15057000,90254820,57476660,249224728,249224728,144373560,369457656,31651863,12834900,306701388]⟩,⟨[fr248,fr17,fr249,fr41,fr2,fr19,fr69,fr25,fr4,fr5,fr6,fr104,fr250,fr251,fr252,fr253,fr111,fr16,fr254],[60,24851100,32131260,827588700,285017772,157830964,260457156,260463156,77010600,15057000,90254820,117646540,189054848,189054848,144373560,369457656,31651863,12834900,306701388]⟩,⟨[fr256,fr1,fr41,fr2,fr19,fr42,fr25,fr4,fr5,fr6,fr104,fr106,fr118,fr137,fr13,fr257,fr119,fr120,fr121],[60,144373560,827588700,285017772,157830964,189054848,6000,77010600,15057000,90254820,117646540,225084096,(-394306860),260457156,24851100,32131260,76675347,12834900,76675347]⟩,⟨[fr256,fr1,fr41,fr2,fr19,fr42,fr25,fr4,fr5,fr27,fr104,fr106,fr118,fr137,fr124,fr125,fr259,fr126,fr121],[60,144373560,827588700,285017772,97661084,249224728,6000,77010600,15057000,90254820,57476660,225084096,(-394306860),260457156,76675347,24851100,32131260,12834900,76675347]⟩,⟨[fr256,fr1,fr41,fr2,fr19,fr42,fr25,fr4,fr5,fr27,fr104,fr106,fr118,fr137,fr128,fr125,fr261,fr129,fr121],[60,144373560,827588700,285017772,97661084,249224728,6000,77010600,15057000,90254820,57476660,225084096,(-394306860),260457156,76675347,24851100,32131260,12834900,76675347]⟩,⟨[fr256,fr41,fr2,fr19,fr42,fr25,fr4,fr5,fr6,fr104,fr105,fr118,fr137,fr257,fr138,fr268,fr139,fr140,fr121],[60,827588700,285017772,157830964,189054848,6000,77010600,15057000,90254820,117646540,144373560,(-394306860),260457156,5976813,24851100,26154447,369457656,12834900,76675347]⟩]
private theorem frk13:FQ.allOk 18 frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointA32_0_63:Rules53 .a 32 ⟨18063129,17676744,-16603074,5470941,8247645,-13717986,-417908,0,5252646,16248754,249583,2733663,-7827037,2521266,380993,0,420208⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 1 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos un ezr erz az z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.so h.cz h.limit h.pay.pos ut ez z0x0 z0x1 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 3 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 5 ζ h.q.hc h.q.hL h.bi h.cz h.limit h.pay.pole.1 re ut ez ezr erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 6 ζ h.q.hc h.q.hL h.bi h.cz h.limit h.pay.pole.1 re ut ez ezr erz z0x0 z0x1 d0x0 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.pos h.pay.floor ezr erz az z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz un ez ezr erz az z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ue ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 ut ue ezr erz z0x0 z0x1 d1x2 d1x3
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 0 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 re un ay ezr z0x0 z0x1 d0x0 d1x3 d2x0
     ·rcases step53 p (62) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 1 ζ h.q.hc h.q.hL h.bi h.cz h.oddLimit re ut ar z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 13 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d3x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 0 h.q.he.1 h.q.hv.2 z0x0 d0x0 d1x3 d3x0 d4x0 d4x1 vr
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.oddLimit re un ezr z0x0 z0x1 d0x0 d1x3 d2x0 d4x0
       ·rcases step53 p (88) with d5x0|d5x0
        ·rcases step53 k (8) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 14 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 15 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d1x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 16 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d4x0 d5x0
    ·rcases step53 a (2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ue ezr erz z0x0 z0x1 d1x3 d2x0
     ·rcases step53 p (88) with d3x0|d3x0
      ·rcases step53 k (8) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 18 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 19 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 16 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.pay.pos h.pay.pole.1 un rb ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ut rb ez ezr erz az z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 0 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x0 z0x2 d0x0 d1x0 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 4 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ay z0x0 z0x2 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 5 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x2 d2x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk z0x0 z0x2 d0x0 d1x0 d2x0 d2x2 d3x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x2 d1x0 d1x5 ve d2x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 25 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 26 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 5 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 27 ζ h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 6 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 7 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 8 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 9 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 28 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 3 ζ h.q.he.1 h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs rv lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 g0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 10 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ur hk rv lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 11 ζ h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie hk lmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 12 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur hk rv y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 13 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ur cm hk rv lmu y d0x0 d1x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 14 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 16 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk4 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 17 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 la high.eq g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 d1x0 d2x1 d2x2
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 1 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 19 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax2 d1x0 d1x1 d1x5 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 20 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·rcases step53 p (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut hg lm high.w2 wax0 wax1 wax2 d0x0 d1x0 d2x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (79) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 22 ζ h.q.hc h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 23 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 24 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 2 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 25 ζ h.q.hc h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 26 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 26 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 29 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 30 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 31 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y
theorem pointA32_1_63:Rules53 .a 32 ⟨17773454,17773354,-16694470,6571981,7221814,-13793195,-1339487,0,2406226,50,250950,1504247,-6471978,1283510,414185,535521,213915⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 30 ζ h.q.hc h.q.hi h.q.hv.1 h.so h.cz h.pay.pos h.pay.pole.1 un ezr erz kz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 31 ζ h.q.hc h.q.hi h.q.hv.1 h.so h.pay.pos h.pay.pole.1 un ezr erz kz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pos un ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz h.limit h.pay.pos ut ez z0x0 z0x1 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 5 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit h.pay.pole.1 re ut ez ezr erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 6 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit re ut ez ezr erz z0x0 z0x1 d0x0 d1x0 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pos h.pay.floor un ezr erz az hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 re ut ez ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x2 d1x3
    ·rcases step53 p (62) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.limit ut z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d5x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 0 h.q.he.1 h.q.hv.2 z0x0 d0x0 d1x3 d2x0 d3x0 d3x1 vr
     ·rcases step53 a (2) with d3x0|d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un ay ezr erz z0x0 z0x1 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 h.oddLimit re un ezr erz z0x0 z0x1 d1x3 d3x0 d4x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 16 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 p (88) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 3 h.q.hv.1 ez z0x0 d0x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 17 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz re ut ez erz z0x0 z0x1 d1x0 d4x0 d5x0
    ·rcases step53 k (8) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 18 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit re ut ez ezr erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·rcases step53 p (87) with d3x0|d3x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 r (1) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 20 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d5x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 22 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x0 d1x3 d2x0 d4x0
       ·rcases step53 p (88) with d5x0|d5x0
        ·rcases step53 r (1) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 23 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0 d5x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 24 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 h.pay.floor un ezr erz az hz.hw z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ut rb ez ezr erz az z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 0 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 4 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ay z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 5 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 6 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 z0x2 d2x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x1 d3x0
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 29 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz uk ez z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d2x2 d3x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d4x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d1x0 d1x5 ve d2x1
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 0 h.q.hv.1 ez kwz z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.pay.pos ut uk ez kz z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.so h.cz h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 30 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv uk cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av yn ya cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av yn ya cm hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 0 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 7 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut av cm hg her z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 9 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos ut av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 10 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos ut av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 11 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 k (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 1 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue hk g0x0 wax0 wax1 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 2 ζ h.q.hc h.q.he.2 h.so h.cz h.pay.pos h.pay.pole.1 re hk hs g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 3 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pos uk hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos re ut ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 5 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hs hX lmu xmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 g0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 12 ζ h.q.he.2 h.q.hi h.so h.cz h.pay.pos ut uv ue hk hs rv lmu xmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 13 ζ h.q.he.2 h.q.hi h.q.hv.2 h.so h.cz h.pay.pos ut uv hk hs lmu xmu y d0x0 d1x0 d1x1 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (0) with d4x0|d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 14 ζ h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue hk xmu y d1x0 d1x1 d2x0 d2x1 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 15 ζ h.q.he.2 h.so h.cz h.pay.pos h.pay.pole.1 re hk hs xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 16 ζ h.q.he.2 h.bi h.cz h.pay.pos uk hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0 d5x0 d5x1 d5x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 17 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos re ut ue hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 18 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 19 ζ h.q.he.2 h.q.hi h.so h.cz h.pay.pos ut uv ue cm hk hs rv lmu xmu y d0x0 d1x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 20 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 22 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (22) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk4 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d0x1 d0x2
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz h.pay.pos h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1
     ·rcases step53 p (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 27 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x2 d1x3 d2x0
      ·rcases step53 b (0) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 28 ζ h.q.hc h.q.hX h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x2 d1x3 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 29 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d1x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 30 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d1x1 d2x0 d3x0
     ·rcases step53 r (21) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 4 h.q.he.2 h.q.ha hg lm d0x0 d1x1 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 31 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 0 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d1x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 0 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d1x3
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x4 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5 d1x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 5 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d1x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 6 ie high.w2 d0x0 d0x1 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 6 ie high.w2 d0x0 d0x1 d1x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor ut uv av lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.floor ut uv av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos un ut av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
