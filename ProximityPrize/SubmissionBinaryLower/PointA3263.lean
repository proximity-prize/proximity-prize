import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsPointA3263
set_option linter.all false
set_option Elab.async false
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
end ProofsPointA3263

section ProofsPointF3263
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18540540 (.sub (.v 0) (.v 1))) (.mul 17517523 (.v 1))) (.mul (-16452444) (.v 2))) (.mul 4584629 (.v 3))) (.mul 9010005 (.sub (.v 4) (.v 5)))) (.mul (-13594034) (.v 6))) (.mul (-1700649) (.sub (.v 7) (.v 5)))) (.mul 2473057 (.v 8))) (.mul 247329 (.v 9))) (.mul 2894909 (.v 10))) (.mul 384569 (.v 11))) (.mul 94624 (.v 12))) (.mul 140018 (.v 13))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr4:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def Bfr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr7:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr10:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def Bfr15:FQ.R:=.le (.neg (.k 32)) (.v 11)
private noncomputable def Bfr16:FQ.R:=.le (.mul (-2) (.k 32)) (.v 12)
private noncomputable def Bfr17:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr18:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def Bfr19:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr20:FQ.R:=.le (.k 32) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr21:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def Bfr22:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def Bfr23:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def Bfr24:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr25:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr26:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def Bfr27:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr28:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr29:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def Bfr30:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def Bfr31:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr32:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr33:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr34:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def Bfr35:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def Bfr36:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr37:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def Bfr39:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def Bfr40:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def Bfr41:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def Bfr42:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr43:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def Bfr44:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr45:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def Bfr46:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def Bfr47:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def Bfr48:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def Bfr49:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def Bfr50:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr51:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def Bfr52:FQ.R:=.le (.v 9) (.k 62)
private noncomputable def Bfr53:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def Bfr54:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr55:FQ.R:=.le (.k 32) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr56:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 40 (.v 3))) (.mul 10 (.v 7))) (.k 2)) (.mul 3 (.add (.add (.v 6) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def Bfr57:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def Bfr58:FQ.R:=.le (.v 6) (.k 62)
private noncomputable def Bfr59:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr60:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def Bfr61:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def Bfr62:FQ.R:=.le (.v 14) (.k 2)
private noncomputable def Bfr63:FQ.R:=.le (.add (.k 62) (.k 1)) (.v 9)
private noncomputable def Bfr64:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 14)
private noncomputable def Bfr65:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def Bfr66:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr67:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def Bfr68:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 7)
private noncomputable def Bfr69:FQ.R:=.le (.v 6) (.k 88)
private noncomputable def Bfr70:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr71:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr72:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def Bfr73:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 9)
private noncomputable def Bfr74:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def Bfr75:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 3)
private noncomputable def Bfr76:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def Bfr77:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def Bfr78:FQ.R:=.le (.v 9) (.k 88)
private noncomputable def Bfr79:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr80:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 4)
private noncomputable def Bfr81:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def Bfr82:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 32))
private noncomputable def Bfr83:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 3))
private noncomputable def Bfr84:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def Bfr85:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr86:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def Bfr87:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.neg (.k 2)))
private noncomputable def Bfr88:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr89:FQ.R:=.le (.mul 32 (.add (.neg (.k 2)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr90:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr91:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr92:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr93:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def Bfr94:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18540540 (.sub (.v 0) (.v 1))) (.mul 17517523 (.v 1))) (.mul (-16452444) (.v 2))) (.mul 4584629 (.v 3))) (.mul 9010005 (.sub (.v 4) (.v 5)))) (.mul (-13594034) (.v 6))) (.mul (-1700649) (.sub (.v 7) (.v 5)))) (.mul 2473057 (.v 8))) (.mul 50 (.v 6))) (.mul 247329 (.v 9))) (.mul 2894909 (.v 10))) (.mul (-6022633) (.v 15))) (.mul 384569 (.v 11))) (.mul 94624 (.v 12))) (.mul 140018 (.v 13))) (.k 0)
private noncomputable def Bfr95:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 8)
private noncomputable def Bfr96:FQ.R:=.le (.k 32) (.v 15)
private noncomputable def Bfr97:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 13)
private noncomputable def Bfr98:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def Bfr99:FQ.R:=.le (.add (.v 14) (.mul 2 (.v 15))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def Bfr100:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18540540 (.sub (.v 0) (.v 1))) (.mul 17517523 (.v 1))) (.mul (-16452444) (.v 2))) (.mul 4584629 (.v 3))) (.mul 9010005 (.sub (.v 4) (.v 5)))) (.mul (-13594034) (.v 6))) (.mul (-1700649) (.sub (.v 7) (.v 5)))) (.mul 2473057 (.v 8))) (.mul 50 (.v 6))) (.mul 247329 (.v 9))) (.mul 2894909 (.v 10))) (.mul (-6022633) (.v 14))) (.mul 384569 (.v 11))) (.mul 94624 (.v 12))) (.mul 140018 (.v 13))) (.k 0)
private noncomputable def Bfr101:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr102:FQ.R:=.le (.sub (.v 14) (.k 32)) (.v 8)
private noncomputable def Bfr103:FQ.R:=.le (.k 32) (.v 14)
private noncomputable def Bfr104:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def Bfr105:FQ.R:=.le (.sub (.add (.mul 2 (.v 14)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def Bfr106:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def Bfr107:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def Bfr108:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr109:FQ.R:=.le (.mul (-15) (.k 32)) (.v 13)
private noncomputable def Bfr110:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def Bfr111:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def Bfr112:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def Bfr113:FQ.R:=.le (.mul (-10) (.k 32)) (.v 13)
private noncomputable def Bfr114:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def Bfr115:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def Bfr116:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def Bfr117:FQ.R:=.le (.v 16) (.mul 2 (.k 32))
private noncomputable def Bfr118:FQ.R:=.le (.mul 2 (.k 32)) (.v 11)
private noncomputable def Bfr119:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def Bfr120:FQ.R:=.le (.v 15) (.mul 2 (.k 32))
private noncomputable def Bfr121:FQ.R:=.le (.v 16) (.mul 3 (.k 32))
private noncomputable def Bfr122:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def Bfr123:FQ.R:=.le (.mul 6 (.k 32)) (.v 13)
private noncomputable def Bfr124:FQ.R:=.le (.v 15) (.mul 3 (.k 32))
private noncomputable def Bfr125:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 7))
private noncomputable def Bfr126:FQ.R:=.eq (.v 14) (.k 32)
private noncomputable def Bfr127:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr128:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr129:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def Bfr130:FQ.R:=.le (.mul 3 (.k 32)) (.v 12)
private noncomputable def Bfr131:FQ.R:=.le (.mul 30 (.k 32)) (.v 13)
private noncomputable def Bfr132:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr133:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr134:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr135:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def Bfr136:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr137:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr138:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr139:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr140:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def Bfr141:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 11)
private noncomputable def Bfr142:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 32))) (.v 12)
private noncomputable def Bfr143:FQ.R:=.le (.mul 2 (.k 32)) (.v 15)
private noncomputable def Bfr144:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 5 (.v 16))) (.v 13)
private noncomputable def Bfr145:FQ.R:=.le (.mul 2 (.k 32)) (.v 0)
private noncomputable def Bfr146:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def Bfr147:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def Bfr148:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 11)
private noncomputable def Bfr149:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 32))) (.v 12)
private noncomputable def Bfr150:FQ.R:=.le (.mul 2 (.k 32)) (.v 14)
private noncomputable def Bfr151:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 5 (.v 15))) (.v 13)
private noncomputable def Bfr152:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def Bfr153:FQ.R:=.eq (.v 14) (.mul 3 (.k 32))
private noncomputable def Bfr154:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def Bfr155:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 14)) (.k 32))
private noncomputable def Bfr156:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def Bfr157:FQ.R:=.le (.mul 4 (.v 14)) (.v 15)
private noncomputable def Bfr158:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def Bfr159:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr160:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def Bfr161:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr162:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def Bfr163:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 32))
private noncomputable def Bfr164:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 32))
private noncomputable def Bfr165:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def Bfr166:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr167:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def Bfr168:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def Bfr169:FQ.R:=.le (.mul 0 (.k 32)) (.v 13)
private noncomputable def Bfr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def Bfr171:FQ.R:=.le (.mul (-13) (.k 32)) (.v 13)
private noncomputable def Bfr172:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def Bfr173:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def Bfr174:FQ.R:=.le (.mul (-3) (.k 32)) (.v 13)
private noncomputable def Bfr175:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def Bfr176:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def Bfr177:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def Bfr178:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr179:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def Bfr180:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def Bfr181:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 32))
private noncomputable def Bfr182:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def Bfr183:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def Bfr184:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 11))
private noncomputable def Bfr185:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr186:FQ.R:=.eq (.v 15) (.k 32)
private noncomputable def Bfr187:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def Bfr188:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr189:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def Bfr190:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr191:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def Bfr192:FQ.R:=.le (.mul (-12) (.k 32)) (.v 13)
private noncomputable def Bfr193:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def Bfr194:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def Bfr195:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)))) (.mul 2 (.v 9))
private noncomputable def Bfr196:FQ.R:=.le (.v 9) (.k 53)
private noncomputable def Bfr197:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def Bfr198:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr199:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr200:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr201:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr202:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr203:FQ.R:=.le (.v 2) (.k 21)
private noncomputable def Bfr204:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 0)
private noncomputable def Bfr205:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 10))
private noncomputable def Bfr206:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr207:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr208:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr209:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def Bfr210:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def Bfr211:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr212:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr213:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr214:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr215:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr216:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr217:FQ.R:=.le (.mul (-9) (.k 32)) (.v 13)
private noncomputable def Bfr218:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr219:FQ.R:=.eq (.v 15) (.mul 2 (.k 32))
private noncomputable def Bfr220:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def Bfr221:FQ.R:=.le (.mul (-6) (.k 32)) (.v 13)
private noncomputable def Bfr222:FQ.R:=.eq (.v 15) (.mul 3 (.k 32))
private noncomputable def Bfr223:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def Bfr224:FQ.R:=.le (.mul 4 (.k 32)) (.v 15)
private noncomputable def Bfr225:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17662273 (.sub (.v 0) (.v 1))) (.mul 17810434 (.v 1))) (.mul (-16729549) (.v 2))) (.mul 4841073 (.v 3))) (.mul 8981588 (.sub (.v 4) (.v 5)))) (.mul (-13822061) (.v 6))) (.mul (-1702505) (.sub (.v 7) (.v 5)))) (.mul 2884682 (.v 8))) (.mul 251475 (.v 9))) (.mul 2104480 (.v 10))) (.mul 467304 (.v 11))) (.mul 160257 (.v 12))) (.k 0)
private noncomputable def Bfr226:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 13)
private noncomputable def Bfr227:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def Bfr228:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def Bfr229:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def Bfr230:FQ.R:=.le (.v 13) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def Bfr231:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul 2 (.v 7)))
private noncomputable def Bfr232:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr233:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.v 13) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def Bfr234:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 13))
private noncomputable def Bfr235:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr236:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 13)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr237:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 13)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def Bfr238:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 13)) (.v 6)) (.v 9)
private noncomputable def Bfr239:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 13))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def Bfr240:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 14)))
private noncomputable def Bfr241:FQ.R:=.le (.sub (.v 13) (.v 14)) (.mul 2 (.k 0))
private noncomputable def Bfr242:FQ.R:=.le (.sub (.v 13) (.v 14)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def Bfr243:FQ.R:=.le (.v 13) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def Bfr244:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 13) (.v 14))
private noncomputable def Bfr245:FQ.R:=.le (.v 13) (.k 2)
private noncomputable def Bfr246:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 13)
private noncomputable def Bfr247:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def Bfr248:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr249:FQ.R:=.le (.v 4) (.k 8)
private noncomputable def Bfr250:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 4)
private noncomputable def Bfr251:FQ.R:=.le (.add (.sub (.v 13) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr252:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def Bfr253:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr254:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr255:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def Bfr256:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17662273 (.sub (.v 0) (.v 1))) (.mul 17810434 (.v 1))) (.mul (-16729549) (.v 2))) (.mul 4841073 (.v 3))) (.mul 8981588 (.sub (.v 4) (.v 5)))) (.mul (-13822061) (.v 6))) (.mul (-1702505) (.sub (.v 7) (.v 5)))) (.mul 2884682 (.v 8))) (.mul 21100895 (.v 6))) (.mul 251475 (.v 9))) (.mul 2104480 (.v 10))) (.mul (-6676885) (.v 14))) (.mul 467304 (.v 11))) (.mul 160257 (.v 12))) (.k 0)
private noncomputable def Bfr257:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 12)
private noncomputable def Bfr258:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def Bfr259:FQ.R:=.le (.add (.v 13) (.mul 2 (.v 14))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def Bfr260:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17662273 (.sub (.v 0) (.v 1))) (.mul 17810434 (.v 1))) (.mul (-16729549) (.v 2))) (.mul 4841073 (.v 3))) (.mul 8981588 (.sub (.v 4) (.v 5)))) (.mul (-13822061) (.v 6))) (.mul (-1702505) (.sub (.v 7) (.v 5)))) (.mul 2884682 (.v 8))) (.mul 21100895 (.v 6))) (.mul 251475 (.v 9))) (.mul 2104480 (.v 10))) (.mul (-6676885) (.v 13))) (.mul 467304 (.v 11))) (.mul 160257 (.v 12))) (.k 0)
private noncomputable def Bfr261:FQ.R:=.le (.sub (.v 13) (.k 32)) (.v 8)
private noncomputable def Bfr262:FQ.R:=.le (.k 32) (.v 13)
private noncomputable def Bfr263:FQ.R:=.le (.sub (.add (.mul 2 (.v 13)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def Bfr264:FQ.R:=.le (.mul (-15) (.k 32)) (.v 12)
private noncomputable def Bfr265:FQ.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def Bfr266:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def Bfr267:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def Bfr268:FQ.R:=.le (.add (.mul 2 (.v 14)) (.v 13)) (.add (.v 7) (.v 4))
private noncomputable def Bfr269:FQ.R:=.le (.mul (-10) (.k 32)) (.v 12)
private noncomputable def Bfr270:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 13) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def Bfr271:FQ.R:=.le (.v 14) (.k 32)
private noncomputable def Bfr272:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def Bfr273:FQ.R:=.le (.v 14) (.mul 2 (.k 32))
private noncomputable def Bfr274:FQ.R:=.le (.mul 6 (.k 32)) (.v 12)
private noncomputable def Bfr275:FQ.R:=.le (.v 14) (.mul 3 (.k 32))
private noncomputable def Bfr276:FQ.R:=.le (.v 7) (.k 10)
private noncomputable def Bfr277:FQ.R:=.le (.k 32) (.v 4)
private noncomputable def Bfr278:FQ.R:=.le (.v 5) (.mul 3 (.k 32))
private noncomputable def Bfr279:FQ.R:=.le (.sub (.mul 4 (.v 4)) (.mul 2 (.add (.v 2) (.v 0)))) (.v 5)
private noncomputable def Bfr280:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 7))
private noncomputable def Bfr281:FQ.R:=.eq (.v 13) (.k 32)
private noncomputable def Bfr282:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 7)
private noncomputable def Bfr283:FQ.R:=.le (.mul 30 (.k 32)) (.v 12)
private noncomputable def Bfr284:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 5 (.v 15))) (.v 12)
private noncomputable def Bfr285:FQ.R:=.le (.sub (.v 14) (.k 32)) (.v 11)
private noncomputable def Bfr286:FQ.R:=.le (.mul 2 (.k 32)) (.v 13)
private noncomputable def Bfr287:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 5 (.v 14))) (.v 12)
private noncomputable def Bfr288:FQ.R:=.eq (.v 8) (.v 13)
private noncomputable def Bfr289:FQ.R:=.eq (.v 13) (.mul 3 (.k 32))
private noncomputable def Bfr290:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 8))
private noncomputable def Bfr291:FQ.R:=.le (.v 14) (.sub (.mul 4 (.v 13)) (.k 32))
private noncomputable def Bfr292:FQ.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def Bfr293:FQ.R:=.le (.mul 4 (.v 13)) (.v 14)
private noncomputable def Bfr294:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 13)) (.v 4))
private noncomputable def Bfr295:FQ.R:=.le (.mul 0 (.k 32)) (.v 12)
private noncomputable def Bfr296:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 3 (.k 32))
private noncomputable def Bfr297:FQ.R:=.le (.v 4) (.k 28)
private noncomputable def Bfr298:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 13)) (.v 0))
private noncomputable def Bfr299:FQ.R:=.le (.mul (-13) (.k 32)) (.v 12)
private noncomputable def Bfr300:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 14))
private noncomputable def Bfr301:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 4)
private noncomputable def Bfr302:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr303:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr304:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def Bfr305:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def Bfr306:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 32))
private noncomputable def Bfr307:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def Bfr308:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr309:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr310:FQ.R:=.le (.mul (-3) (.k 32)) (.v 12)
private noncomputable def Bfr311:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def Bfr312:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def Bfr313:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def Bfr314:FQ.R:=.le (.mul (-12) (.k 32)) (.v 12)
private noncomputable def Bfr315:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def Bfr316:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13))
private noncomputable def Bfr317:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)))) (.mul 2 (.v 9))
private noncomputable def Bfr318:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 13))
private noncomputable def Bfr319:FQ.R:=.le (.v 9) (.k 79)
private noncomputable def Bfr320:FQ.R:=.le (.add (.k 79) (.k 1)) (.v 9)
private noncomputable def Bfr321:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr322:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr323:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.k 0)
private noncomputable def Bfr324:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def Bfr325:FQ.R:=.le (.mul (-9) (.k 32)) (.v 12)
private noncomputable def Bfr326:FQ.R:=.eq (.v 14) (.mul 2 (.k 32))
private noncomputable def Bfr327:FQ.R:=.le (.mul (-6) (.k 32)) (.v 12)
private noncomputable def Bfr328:FQ.R:=.le (.mul 4 (.k 32)) (.v 14)
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr145,Bfr146],[1,1]⟩,⟨[Bfr133,Bfr137],[1,1]⟩,⟨[Bfr137,Bfr133],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr136,Bfr137,Bfr138],[1,1,1]⟩,⟨[Bfr136,Bfr204,Bfr205],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr66,Bfr67,Bfr81,Bfr82,Bfr83],[4,4,4,1,4]⟩,⟨[Bfr178,Bfr179,Bfr180,Bfr181,Bfr182,Bfr183,Bfr184],[10,12,(-6),1,(-6),2,10]⟩,⟨[Bfr200,Bfr32,Bfr179,Bfr201,Bfr198,Bfr202,Bfr203],[7,6,8,2,3,3,12]⟩,⟨[Bfr200,Bfr2,Bfr211,Bfr59,Bfr212,Bfr213],[2,1,1,(-3),1,1]⟩,⟨[Bfr214,Bfr211,Bfr59,Bfr212,Bfr215],[1,1,(-5),1,1]⟩,⟨[Bfr200,Bfr54,Bfr277,Bfr278,Bfr279,Bfr59,Bfr280],[2,2,4,1,1,(-2),2]⟩,⟨[Bfr200,Bfr2,Bfr211,Bfr213,Bfr59,Bfr212],[2,1,1,1,(-3),1]⟩]
private theorem Bfrk2:FQ.allOk 6 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr32,Bfr54,Bfr55,Bfr56,Bfr57,Bfr58,Bfr59,Bfr60,Bfr61],[10,135,20,1,1,5,(-135),65,80]⟩,⟨[Bfr66,Bfr67,Bfr55,Bfr56,Bfr68,Bfr53,Bfr69,Bfr70],[93,93,10,1,15,98,3,60]⟩,⟨[Bfr17,Bfr24,Bfr31,Bfr66,Bfr159,Bfr160,Bfr161,Bfr162,Bfr163],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr17,Bfr24,Bfr31,Bfr66,Bfr159,Bfr160,Bfr161,Bfr162,Bfr164],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr17,Bfr24,Bfr31,Bfr66,Bfr159,Bfr160,Bfr162,Bfr296,Bfr297],[14,6,6,2,2,12,(-6),1,10]⟩]
private theorem Bfrk3:FQ.allOk 8 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr90,Bfr17,Bfr24,Bfr254,Bfr66,Bfr303,Bfr304,Bfr305,Bfr306,Bfr307],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr17,Bfr254,Bfr66,Bfr303,Bfr304,Bfr308,Bfr305,Bfr306,Bfr175,Bfr309],[14,6,2,2,12,6,(-6),1,16,6]⟩]
private theorem Bfrk4:FQ.allOk 9 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr225,Bfr1,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr11,Bfr12,Bfr13],[2,5769364,11321617,296922,600,502950,4208960,3643593,10915773,3642993,13085356,(-9680946),934608,320514]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr2,Bfr66,Bfr44,Bfr27,Bfr28,Bfr9,Bfr227,Bfr29,Bfr71,Bfr73,Bfr74],[2,5769364,934608,23953102,296322,14558166,7279083,3572070,14943514,320514,3070123,5429628,502950,1856358]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr27,Bfr84,Bfr28,Bfr85,Bfr247,Bfr87],[3,8654046,1401912,5171356,44340208,3917938,3473455,754425,6313440,9210369,36294827,25310704,480771,1447710]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr247,Bfr88,Bfr89,Bfr50,Bfr70,Bfr91],[12,34616184,5607648,52341424,133424340,27952244,26174312,3017700,1923084,113523308,22589987,96057340,87348996,25253760]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr2,Bfr248,Bfr66,Bfr4,Bfr5,Bfr247,Bfr88,Bfr89,Bfr50,Bfr70,Bfr249],[4,11538728,1869216,44474780,26174312,592644,1005900,8417920,641028,55288244,5348803,66918196,29116332,26171912]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr2,Bfr66,Bfr4,Bfr5,Bfr85,Bfr247,Bfr88,Bfr89,Bfr50,Bfr70,Bfr132],[4,11538728,1869216,70646692,592644,1005900,8417920,2400,641028,55288244,11891781,66918196,29116332,26174312]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr42,Bfr17,Bfr66,Bfr25,Bfr4,Bfr5,Bfr28,Bfr104,Bfr247,Bfr70,Bfr72],[2,5769364,934608,21500685,27974983,14118983,13822661,502950,4208960,6143437,965140,320514,14558166,28380827]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr2,Bfr66,Bfr4,Bfr5,Bfr104,Bfr247,Bfr92,Bfr253,Bfr70,Bfr93,Bfr254],[2,5769364,934608,35324546,296322,502950,4208960,965140,320514,33459098,13822661,14558166,27644122,28380827]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr2,Bfr66,Bfr4,Bfr5,Bfr10,Bfr104,Bfr247,Bfr92,Bfr70,Bfr93,Bfr255],[1,2884682,467304,11118695,148161,251475,2104480,6543578,482570,160257,(-3636690),7279083,13822061,7279083]⟩]
private theorem Bfrk5:FQ.allOk 13 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14],[1,2473057,5863833,1023017,247329,2894909,1940944,5368412,1940944,6284678,600,(-4584029),384569,94624,140018]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr2,Bfr3,Bfr44,Bfr27,Bfr28,Bfr9,Bfr21,Bfr29,Bfr71,Bfr73,Bfr74],[1,2473057,384569,94624,13746076,1023017,7309356,3654678,2969850,6741297,140018,759769,3426469,247329,456019]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr27,Bfr84,Bfr28,Bfr85,Bfr86,Bfr87],[4,9892228,1538276,378496,13983640,53821800,2262252,6354320,989316,11579636,6078152,40392496,35591744,560072,2849213]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr86,Bfr88,Bfr89,Bfr50,Bfr70],[12,29676684,4614828,1135488,50275024,147063144,12864908,25141112,2967948,34738908,1680216,112853384,19665707,96864880,87712272]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr42,Bfr2,Bfr3,Bfr4,Bfr90,Bfr84,Bfr86,Bfr88,Bfr89,Bfr50,Bfr91],[4,9892228,1538276,378496,25138712,44928980,4092068,989316,4096312,25141112,560072,29237424,4460143,65809776,11579636]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr2,Bfr3,Bfr4,Bfr5,Bfr10,Bfr86,Bfr88,Bfr89,Bfr92,Bfr70,Bfr93],[4,9892228,1538276,378496,44928980,4092068,989316,11579636,25141112,560072,29237424,4460143,15527552,29237424,25138712]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr31,Bfr17,Bfr32,Bfr66,Bfr4,Bfr226,Bfr8,Bfr9,Bfr20,Bfr227,Bfr228,Bfr229],[1548,4465487736,723386592,5567603088,26978303360,3907282092,229353228,208298020,1052661820,3150091112,22761400584,1746118367,248077836,147735420,180985280]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr31,Bfr17,Bfr66,Bfr230,Bfr4,Bfr27,Bfr28,Bfr20,Bfr227,Bfr228,Bfr29,Bfr231],[4,11538728,1869216,526238114,500049996,592644,186314138,1005900,14558166,566968192,78406229,641028,14558166,6140246,200872304]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr31,Bfr17,Bfr32,Bfr66,Bfr230,Bfr27,Bfr9,Bfr20,Bfr227,Bfr228,Bfr29,Bfr232],[12,34616184,5607648,18405664,121340364,25814656,1777932,14498330,43674498,176135976,13484303,1923084,590170,18420738,1508850]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr66,Bfr230,Bfr5,Bfr44,Bfr27,Bfr28,Bfr8,Bfr9,Bfr20,Bfr227,Bfr228,Bfr233],[212,611552584,99068448,31410132,773827270,225817600,940188498,220332160,115222520,551250638,1164470296,269096473,33974484,25863230,26656350]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr17,Bfr32,Bfr66,Bfr44,Bfr27,Bfr9,Bfr20,Bfr227,Bfr228,Bfr29,Bfr234,Bfr235],[12,34616184,5607648,59806024,5613815,1777932,27450006,43674498,130280306,13484303,1923084,590170,18420738,22927835,1508850]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr66,Bfr230,Bfr5,Bfr44,Bfr27,Bfr28,Bfr8,Bfr9,Bfr20,Bfr227,Bfr228,Bfr236],[212,611552584,99068448,31410132,2081497270,328922350,253661748,117227410,1437981020,654355388,399986296,319391473,33974484,51010730,26656350]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr66,Bfr230,Bfr5,Bfr44,Bfr27,Bfr28,Bfr8,Bfr9,Bfr20,Bfr227,Bfr228,Bfr237],[212,611552584,99068448,31410132,1830022270,160434100,452326998,285715660,1070827520,485867138,752051296,289214473,33974484,35922230,26656350]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr31,Bfr17,Bfr32,Bfr14,Bfr66,Bfr4,Bfr238,Bfr8,Bfr9,Bfr20,Bfr227,Bfr229],[1548,4465487736,723386592,7146595818,29083627000,2328289362,1052661820,229353228,60562600,147735420,4729083842,22761400584,1746118367,248077836,180985280]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr31,Bfr17,Bfr24,Bfr32,Bfr66,Bfr226,Bfr8,Bfr9,Bfr20,Bfr227,Bfr239,Bfr229],[108,311545656,50468832,475781468,2389370280,297947160,116713632,16001388,135796500,126241332,1754967624,149649367,17307756,4844140,12626880]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr42,Bfr2,Bfr66,Bfr230,Bfr5,Bfr6,Bfr28,Bfr8,Bfr20,Bfr227,Bfr239,Bfr231],[4,11538728,1869216,5750880,27006912,592644,41262812,8417920,8998332,28803532,19057332,13997899,641028,335300,46292312]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr31,Bfr2,Bfr17,Bfr32,Bfr66,Bfr230,Bfr27,Bfr9,Bfr20,Bfr227,Bfr29,Bfr232],[4,11538728,1869216,3577818,8262380,35725428,8998332,592644,5029500,14558166,56351312,4101321,641028,6140246,502950]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr2,Bfr66,Bfr230,Bfr5,Bfr6,Bfr7,Bfr28,Bfr8,Bfr9,Bfr20,Bfr227,Bfr233],[4,11538728,1869216,10319759,592644,15088500,8417920,13572861,15543471,7541850,13572861,16115312,4101321,641028,502950]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr17,Bfr66,Bfr5,Bfr27,Bfr226,Bfr7,Bfr8,Bfr9,Bfr20,Bfr227,Bfr234,Bfr235],[4,11538728,1869216,22118432,592644,1244046,7173874,4800,8257580,3248302,41267612,4101321,641028,7541850,502950]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr17,Bfr66,Bfr27,Bfr28,Bfr9,Bfr20,Bfr227,Bfr239,Bfr29,Bfr236,Bfr52,Bfr53],[13076,37720101832,6110467104,97953780560,1937353236,47590644654,30783320708,142963021288,10947638129,2095520532,1177419392,20072464174,220766136,685503348,55443384828]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr66,Bfr230,Bfr27,Bfr9,Bfr20,Bfr227,Bfr239,Bfr29,Bfr236,Bfr63,Bfr246,Bfr65],[7000,20192774000,3271128000,1037127000,25095723830,25476790500,58553421500,3496976540,1121799000,362300952,10745430500,149828027,373766090,18543995950,35640360605]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr17,Bfr66,Bfr27,Bfr28,Bfr9,Bfr20,Bfr227,Bfr239,Bfr29,Bfr236,Bfr71,Bfr72],[36,103848552,16822944,646036896,5333796,131023494,172597068,537851796,23499889,5769252,2682400,55262214,502950,228781418,171515988]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr42,Bfr2,Bfr17,Bfr66,Bfr44,Bfr27,Bfr9,Bfr227,Bfr239,Bfr29,Bfr246,Bfr75],[2,5769364,934608,4010192,1436582,3133930,296322,4499166,7279083,18296514,320514,167650,3070123,2514750,4849642]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr2,Bfr66,Bfr230,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr20,Bfr227,Bfr237,Bfr245],[4,11538728,1869216,2777909,592644,21376575,8417920,45003636,19314396,27402786,6056312,4101321,641028,502950,13829925]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr17,Bfr66,Bfr230,Bfr27,Bfr28,Bfr9,Bfr20,Bfr227,Bfr29,Bfr237,Bfr246,Bfr76],[4,11538728,1869216,14637058,592644,44735166,14558166,23991734,28781760,9782683,641028,6140246,502950,9528666,22725448]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr66,Bfr5,Bfr6,Bfr28,Bfr8,Bfr20,Bfr227,Bfr239,Bfr246,Bfr77,Bfr78,Bfr132],[206,594244492,96264624,30521166,433522880,269930878,1676865118,884710988,33046407,33012942,57153692,857305380,1962757178,119657226,2814441410]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr17,Bfr66,Bfr230,Bfr27,Bfr28,Bfr9,Bfr227,Bfr239,Bfr29,Bfr237,Bfr77,Bfr72],[750,2163511500,350478000,6059439780,111120750,640162830,2729656125,1431836050,8587382740,120192750,49675466,1151296125,19789926,2082481430,3573249750]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr42,Bfr2,Bfr66,Bfr230,Bfr27,Bfr9,Bfr20,Bfr227,Bfr29,Bfr246,Bfr73,Bfr74],[8,23077456,3738432,43658292,45263656,1185288,29116332,29116332,66918196,1786035,1282056,12280492,29116332,2011800,14569572]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr42,Bfr17,Bfr66,Bfr230,Bfr27,Bfr28,Bfr9,Bfr227,Bfr239,Bfr29,Bfr246,Bfr75],[2,5769364,934608,7696357,3946931,296322,2249583,7279083,813001,18296514,320514,167650,3070123,4764333,4849642]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr104,Bfr247,Bfr50,Bfr70,Bfr251,Bfr234],[12,34616184,5607648,165864732,133424340,27952244,26174312,3017700,25253760,34171667,1923084,96057340,87348996,227046616,113523308]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr42,Bfr2,Bfr66,Bfr25,Bfr5,Bfr104,Bfr247,Bfr50,Bfr70,Bfr251,Bfr234,Bfr236],[12,34616184,5607648,158320482,39875640,38011244,36233312,25253760,44230667,1923084,55821340,87348996,307518616,93405308,1508850]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr42,Bfr2,Bfr66,Bfr25,Bfr5,Bfr104,Bfr247,Bfr50,Bfr70,Bfr251,Bfr234,Bfr237],[6,17308092,2803824,79160241,12393570,21520372,20631406,12626880,22744021,961542,17851670,43674498,151244558,49217404,754425]⟩]
private theorem Bfrk6:FQ.allOk 14 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr225,Bfr1,Bfr15,Bfr42,Bfr2,Bfr66,Bfr4,Bfr84,Bfr247,Bfr88,Bfr89,Bfr50,Bfr135,Bfr252,Bfr229],[36,103848552,16822944,298681608,147735420,5333796,4844140,488106408,5769252,177867788,27094427,602263764,268149020,21044800,4208960]⟩,⟨[Bfr260,Bfr15,Bfr31,Bfr2,Bfr66,Bfr25,Bfr4,Bfr27,Bfr101,Bfr261,Bfr262,Bfr185,Bfr104,Bfr257,Bfr263],[12,5607648,28130144,79116896,27952244,26174312,3017700,25253760,36841476,34616184,181540180,59215864,34171667,1923084,113523308]⟩,⟨[Bfr260,Bfr15,Bfr31,Bfr2,Bfr66,Bfr25,Bfr4,Bfr27,Bfr101,Bfr261,Bfr262,Bfr185,Bfr108,Bfr264,Bfr265],[12,5607648,28130144,79116896,27952244,26174312,3017700,25253760,36841476,34616184,181540180,59215864,1436063,1923084,113523308]⟩,⟨[Bfr260,Bfr1,Bfr2,Bfr66,Bfr4,Bfr5,Bfr185,Bfr110,Bfr281,Bfr118,Bfr274,Bfr276,Bfr92,Bfr70,Bfr127],[1,2884682,38763768,148161,251475,2104480,21101495,(-4841073),6676885,467304,160257,6543578,(-4371946),7279083,13822661]⟩,⟨[Bfr260,Bfr1,Bfr31,Bfr17,Bfr66,Bfr25,Bfr4,Bfr90,Bfr27,Bfr185,Bfr140,Bfr281,Bfr118,Bfr274,Bfr282],[2,5769364,8414231,27974983,5137395,4841073,502950,6140246,4208960,6143437,8981588,13353770,934608,320514,28380827]⟩,⟨[Bfr260,Bfr1,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr6,Bfr128,Bfr7,Bfr185,Bfr110,Bfr281,Bfr129,Bfr283],[3,8654046,28989593,6988061,6543578,754425,6313440,32746572,26202994,2177833,24014335,(-1436063),20030655,1401912,480771]⟩,⟨[Bfr260,Bfr1,Bfr15,Bfr31,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr185,Bfr281,Bfr170,Bfr299,Bfr302,Bfr70],[12,34616184,5607648,104811976,229481680,27952244,26174312,3017700,25253760,96057340,80122620,(-1436063),1923084,113523308,87348996]⟩,⟨[Bfr260,Bfr1,Bfr15,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr281,Bfr173,Bfr310,Bfr176,Bfr70,Bfr50,Bfr311],[12,34616184,5607648,133424340,27952244,26174312,3017700,25253760,80122620,(-1436063),1923084,200869316,87348996,96057340,87346008]⟩,⟨[Bfr260,Bfr1,Bfr15,Bfr31,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr281,Bfr173,Bfr310,Bfr70,Bfr50,Bfr188],[12,34616184,5607648,200869316,133424340,27952244,26174312,3017700,25253760,80122620,(-1436063),1923084,87348996,96057340,113523308]⟩]
private theorem Bfrk7:FQ.allOk 14 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr17,Bfr3,Bfr4,Bfr6,Bfr8,Bfr9,Bfr18,Bfr19,Bfr20,Bfr21,Bfr22,Bfr23],[1548,3828292236,595312812,146477952,14015180732,1583630316,133903118,8597374388,8711317868,11030464154,1301782610,11716972290,2427085867,216747864,56971740,248962174]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr17,Bfr24,Bfr25,Bfr26,Bfr4,Bfr27,Bfr28,Bfr20,Bfr21,Bfr22,Bfr29,Bfr30],[2,4946114,769138,189248,300728390,306593447,2046034,98088557,494658,7309356,18855695,42018952,280036,8332373,1519538,106420930]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr31,Bfr17,Bfr32,Bfr3,Bfr26,Bfr27,Bfr9,Bfr20,Bfr21,Bfr22,Bfr29,Bfr33],[84,207736788,32303796,7948416,121811092,824466456,189159580,85933428,99221378,306992952,1207114056,103615385,11761512,4656802,63820596,10387818]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr17,Bfr3,Bfr26,Bfr5,Bfr6,Bfr28,Bfr8,Bfr9,Bfr20,Bfr21,Bfr22,Bfr34],[212,524288084,81528628,20060288,1860275744,216879604,759881986,613720708,1443086536,100259336,1496335004,1127632264,291248201,29683816,26624234,26216874]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr17,Bfr32,Bfr3,Bfr5,Bfr27,Bfr8,Bfr9,Bfr20,Bfr21,Bfr22,Bfr35,Bfr36],[84,207736788,32303796,7948416,788600632,44290019,85933428,130659654,112512702,194480250,890822714,103615385,11761512,4656802,158145671,10387818]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr17,Bfr3,Bfr26,Bfr5,Bfr6,Bfr28,Bfr8,Bfr9,Bfr20,Bfr21,Bfr22,Bfr37],[212,524288084,81528628,20060288,509859404,216879604,2045992786,613720708,295479976,1401209876,922531724,375752104,340714001,29683816,51357134,26216874]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr17,Bfr3,Bfr26,Bfr5,Bfr6,Bfr28,Bfr8,Bfr9,Bfr20,Bfr21,Bfr22,Bfr38],[212,524288084,81528628,20060288,900639224,216879604,1798663786,613720708,354838936,1040109536,952211204,722012704,311034521,29683816,36517394,26216874]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr31,Bfr17,Bfr32,Bfr3,Bfr4,Bfr39,Bfr40,Bfr8,Bfr9,Bfr20,Bfr21,Bfr23],[1548,3828292236,595312812,146477952,8069176401,31455316144,3647795889,1583630316,76931378,56971740,1301782610,2459956759,25351001664,2427085867,216747864,248962174]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr31,Bfr17,Bfr24,Bfr32,Bfr3,Bfr40,Bfr8,Bfr9,Bfr20,Bfr21,Bfr41,Bfr23],[108,267090156,41533452,10219392,649602016,2692905042,305530758,147658344,110485836,133557660,107521464,1907818824,192522287,15121944,3114026,17369454]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr42,Bfr2,Bfr3,Bfr26,Bfr5,Bfr6,Bfr28,Bfr8,Bfr20,Bfr21,Bfr41,Bfr30],[4,9892228,1538276,378496,6261764,26541692,4092068,39980852,11579636,9451104,27121248,19344264,14073559,560072,329772,44927432]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr31,Bfr2,Bfr17,Bfr32,Bfr3,Bfr26,Bfr27,Bfr9,Bfr20,Bfr21,Bfr29,Bfr33],[4,9892228,1538276,378496,2917746,9313604,33938248,9451104,4092068,4946580,14618712,54820592,4490561,560072,3039076,494658]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr42,Bfr2,Bfr17,Bfr3,Bfr26,Bfr5,Bfr6,Bfr8,Bfr9,Bfr20,Bfr21,Bfr34],[4,9892228,1538276,378496,7417470,19206764,23160976,4092068,14839740,11579636,29237424,29237424,15247952,4490561,560072,494658]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr17,Bfr43,Bfr3,Bfr5,Bfr44,Bfr27,Bfr7,Bfr9,Bfr20,Bfr21,Bfr35,Bfr36],[4,9892228,1538276,378496,14161528,4800,4092068,1615326,2608390,9964310,9308804,39985652,4490561,560072,7417470,494658]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr17,Bfr3,Bfr27,Bfr28,Bfr9,Bfr20,Bfr21,Bfr41,Bfr29,Bfr37,Bfr52,Bfr53],[13076,32337693332,5028624244,1237303424,95612068708,13376970292,47788569528,30675789956,140034218248,12600434649,1830875368,1186624064,9934739444,222492012,770782212,55528576896]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr3,Bfr26,Bfr27,Bfr9,Bfr20,Bfr21,Bfr41,Bfr29,Bfr37,Bfr63,Bfr64,Bfr65],[10500,25967098500,4037974500,993552000,10741678500,36820879320,38374119000,86375331000,6517960285,1470189000,555583108,7977574500,215917908,498369360,27881193300,52504520920]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr17,Bfr3,Bfr27,Bfr28,Bfr9,Bfr20,Bfr21,Bfr41,Bfr29,Bfr37,Bfr71,Bfr72],[12,29676684,4614828,1135488,210048528,12276204,43856136,54824880,176326488,9074723,1680216,879392,9117228,164886,73244350,58032792]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr42,Bfr2,Bfr17,Bfr3,Bfr44,Bfr27,Bfr9,Bfr21,Bfr41,Bfr29,Bfr64,Bfr75],[1,2473057,384569,94624,2428886,1460167,327870,1023017,2362776,3654678,8390157,140018,82443,759769,1236645,2841701]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr2,Bfr3,Bfr26,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr20,Bfr21,Bfr38,Bfr62],[4,9892228,1538276,378496,3917541,4092068,21024165,11579636,44860726,18997958,27550096,5354792,4490561,560072,494658,13601895]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr17,Bfr3,Bfr26,Bfr27,Bfr28,Bfr9,Bfr20,Bfr21,Bfr29,Bfr38,Bfr64,Bfr76],[16,39568912,6153104,1513984,58170500,16368272,177192768,58474848,93813164,113798220,41057007,2240288,12156304,1978632,38688528,92379052]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr17,Bfr3,Bfr27,Bfr28,Bfr9,Bfr21,Bfr41,Bfr29,Bfr64,Bfr77,Bfr78,Bfr79],[46,113760622,17690174,4352704,266757617,47058782,168115188,168317877,427626082,6440828,5876321,34949374,88144815,214075966,6251829,16348884]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr42,Bfr2,Bfr3,Bfr27,Bfr28,Bfr9,Bfr21,Bfr41,Bfr29,Bfr38,Bfr77,Bfr80],[16,39568912,6153104,1513984,58416257,92315452,16368272,58474848,40922160,111158472,2240288,1154202,12156304,247329,48764936,77377056]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr42,Bfr2,Bfr3,Bfr26,Bfr27,Bfr9,Bfr20,Bfr21,Bfr29,Bfr64,Bfr73,Bfr74],[4,9892228,1538276,378496,21471248,22546492,4092068,14618712,14618712,32904888,1484925,560072,3039076,14618712,989316,7763776]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr42,Bfr2,Bfr17,Bfr3,Bfr5,Bfr27,Bfr8,Bfr9,Bfr21,Bfr41,Bfr64,Bfr75],[1,2473057,384569,94624,2428886,1460167,5053422,1023017,1603007,1291902,2362776,8390157,140018,82443,1236645,2841701]⟩,⟨[Bfr100,Bfr15,Bfr16,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr6,Bfr27,Bfr101,Bfr102,Bfr103,Bfr104,Bfr97,Bfr105],[12,4614828,1135488,163127808,34209760,12864908,25141112,2967948,78630424,34738908,96864880,29676684,183111856,36760985,1680216,112853384]⟩,⟨[Bfr100,Bfr15,Bfr16,Bfr42,Bfr2,Bfr24,Bfr66,Bfr25,Bfr4,Bfr27,Bfr101,Bfr102,Bfr106,Bfr107,Bfr108,Bfr109],[12,4614828,1135488,92869336,225693568,78630424,12864908,25141112,2967948,34738908,18234456,29676684,42594912,70258472,1183331,1680216]⟩,⟨[Bfr100,Bfr1,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr6,Bfr101,Bfr110,Bfr126,Bfr118,Bfr122,Bfr123,Bfr127],[3,7419171,12568606,36765786,3216227,6285278,741987,8684727,2288152,24216220,(-1183331),18067899,1153707,283872,420054,28213346]⟩,⟨[Bfr100,Bfr1,Bfr2,Bfr3,Bfr4,Bfr44,Bfr27,Bfr128,Bfr7,Bfr110,Bfr126,Bfr129,Bfr130,Bfr131,Bfr50,Bfr132],[1,2473057,15998635,1023017,247329,12075746,2894909,650,1518238,(-4584629),6022633,384569,94624,140018,16452444,6285278]⟩,⟨[Bfr100,Bfr1,Bfr42,Bfr17,Bfr66,Bfr25,Bfr4,Bfr5,Bfr110,Bfr126,Bfr129,Bfr130,Bfr131,Bfr72,Bfr70,Bfr133],[1,2473057,13593984,10736824,5774300,6797317,247329,2894909,9010005,6022633,384569,94624,140018,14106673,7309356,1851411]⟩,⟨[Bfr100,Bfr1,Bfr42,Bfr66,Bfr25,Bfr4,Bfr5,Bfr44,Bfr110,Bfr126,Bfr129,Bfr130,Bfr131,Bfr50,Bfr70,Bfr134],[3,7419171,12568606,3216227,6285278,741987,8684727,28213346,(-1183331),18067899,1153707,283872,420054,24216220,21928068,36765786]⟩,⟨[Bfr100,Bfr1,Bfr42,Bfr2,Bfr3,Bfr4,Bfr84,Bfr128,Bfr110,Bfr126,Bfr129,Bfr130,Bfr131,Bfr50,Bfr135,Bfr91],[1,2473057,13593984,3922889,1023017,247329,6285278,7309356,1700649,6022633,384569,94624,140018,16452444,13594634,2894909]⟩,⟨[Bfr100,Bfr1,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr110,Bfr126,Bfr129,Bfr130,Bfr131,Bfr92,Bfr70,Bfr139],[3,7419171,12568606,36765786,3216227,6285278,741987,8684727,(-1183331),18067899,1153707,283872,420054,24216220,21928068,28213346]⟩,⟨[Bfr100,Bfr1,Bfr15,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr126,Bfr173,Bfr13,Bfr174,Bfr176,Bfr50,Bfr70],[12,29676684,4614828,163127808,147063144,12864908,25141112,2967948,34738908,72271596,(-1183331),1135488,1680216,112853384,96864880,87712272]⟩]
private theorem Bfrk8:FQ.allOk 15 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr225,Bfr1,Bfr15,Bfr2,Bfr32,Bfr66,Bfr5,Bfr6,Bfr7,Bfr240,Bfr8,Bfr20,Bfr227,Bfr239,Bfr236,Bfr241],[300,865404600,140191200,2200766020,2961321610,44448300,631344000,4288722860,1453583060,2747518560,2509432350,297592355,48077100,2001344,34719234,2747518560]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr66,Bfr242,Bfr44,Bfr27,Bfr243,Bfr20,Bfr227,Bfr239,Bfr29,Bfr236,Bfr244,Bfr50,Bfr51],[300,865404600,140191200,44448300,453415260,3963015410,1091862450,2747518560,297592355,48077100,2001344,460518450,34719234,453415260,5018864700,3440546030]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr66,Bfr5,Bfr242,Bfr6,Bfr7,Bfr28,Bfr8,Bfr20,Bfr227,Bfr239,Bfr236,Bfr244,Bfr245],[300,865404600,140191200,44448300,631344000,2241216395,2007056090,693027470,1521111180,1748876760,297592355,48077100,2001344,34719234,2241216395,2747518560]⟩,⟨[Bfr225,Bfr1,Bfr15,Bfr42,Bfr2,Bfr66,Bfr4,Bfr5,Bfr240,Bfr247,Bfr89,Bfr50,Bfr70,Bfr231,Bfr241,Bfr250],[4,11538728,1869216,55288244,70649092,592644,1005900,8417920,26174312,641028,18435959,66918196,29116332,26174312,26174312,81464956]⟩,⟨[Bfr256,Bfr15,Bfr31,Bfr2,Bfr17,Bfr14,Bfr66,Bfr25,Bfr4,Bfr5,Bfr226,Bfr102,Bfr103,Bfr257,Bfr258,Bfr259],[5,2336520,36394170,23352088,2227896,10458182,19176764,18435959,1257375,10522400,12131805,14423410,45521759,801285,9651400,22589987]⟩,⟨[Bfr256,Bfr15,Bfr31,Bfr2,Bfr17,Bfr14,Bfr66,Bfr25,Bfr4,Bfr5,Bfr226,Bfr102,Bfr103,Bfr104,Bfr257,Bfr259],[5,2336520,36394170,27212648,9949016,16249022,21107044,20366239,1257375,10522400,12131805,14423410,37800639,2412850,801285,28380827]⟩,⟨[Bfr256,Bfr15,Bfr31,Bfr2,Bfr14,Bfr66,Bfr4,Bfr5,Bfr226,Bfr102,Bfr103,Bfr185,Bfr266,Bfr267,Bfr264,Bfr268],[4,1869216,20313314,50404676,9693795,10274790,1005900,8417920,9705444,11538728,23629666,18484168,9682146,6844967,641028,19399239]⟩,⟨[Bfr260,Bfr1,Bfr31,Bfr2,Bfr66,Bfr25,Bfr4,Bfr27,Bfr101,Bfr262,Bfr185,Bfr110,Bfr12,Bfr271,Bfr269,Bfr272],[6,17308092,14065072,39558448,13976122,13087156,1508850,12626880,18420738,73461998,29607932,(-2872126),2803824,28380827,961542,28380827]⟩,⟨[Bfr260,Bfr1,Bfr31,Bfr2,Bfr66,Bfr25,Bfr4,Bfr27,Bfr101,Bfr262,Bfr185,Bfr110,Bfr273,Bfr118,Bfr16,Bfr272],[6,17308092,14065072,39558448,13976122,13087156,1508850,12626880,18420738,73461998,29607932,(-2872126),28380827,2803824,961542,28380827]⟩,⟨[Bfr260,Bfr1,Bfr31,Bfr2,Bfr66,Bfr4,Bfr27,Bfr262,Bfr110,Bfr275,Bfr118,Bfr274,Bfr272,Bfr276,Bfr50,Bfr29],[2,5769364,14557668,7679224,296322,502950,7279083,41936874,(-9682146),13822661,934608,320514,13822661,13087156,33459098,3070123]⟩,⟨[Bfr260,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr6,Bfr128,Bfr185,Bfr110,Bfr147,Bfr285,Bfr286,Bfr287,Bfr272,Bfr288],[6,55801353,13976122,13087156,1508850,12626880,35047008,39360753,43673004,(-2872126),2177833,2803824,7692918,961542,7611534,(-17308092)]⟩,⟨[Bfr260,Bfr31,Bfr2,Bfr66,Bfr4,Bfr27,Bfr101,Bfr185,Bfr110,Bfr140,Bfr285,Bfr287,Bfr272,Bfr289,Bfr290,Bfr291],[6,14065072,39558448,888966,1508850,12626880,18420738,29607932,(-29046438),13087156,2803824,961542,28380827,(-1923554),5769364,20769293]⟩,⟨[Bfr260,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr6,Bfr128,Bfr7,Bfr185,Bfr110,Bfr287,Bfr289,Bfr290,Bfr292,Bfr293],[3,28989593,6988061,6543578,754425,6313440,32746572,26202994,2177833,24014335,(-1436063),480771,(-961777),2884682,1401912,2403855]⟩,⟨[Bfr260,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr6,Bfr128,Bfr7,Bfr261,Bfr185,Bfr110,Bfr285,Bfr287,Bfr272,Bfr158],[3,28989593,6988061,6543578,754425,6313440,17523504,18591460,2177833,4807587,24014335,(-1436063),1401912,480771,3805767,3846459]⟩,⟨[Bfr256,Bfr1,Bfr17,Bfr14,Bfr66,Bfr25,Bfr4,Bfr5,Bfr226,Bfr103,Bfr185,Bfr166,Bfr294,Bfr168,Bfr12,Bfr295],[12,34616184,314765464,64440380,101542360,99764428,3017700,25253760,29116332,106990804,87346008,127213636,(-93556712),35358995,5607648,1923084]⟩,⟨[Bfr256,Bfr1,Bfr15,Bfr2,Bfr66,Bfr4,Bfr6,Bfr27,Bfr226,Bfr103,Bfr298,Bfr294,Bfr170,Bfr299,Bfr300,Bfr301],[2,5769364,934608,4293710,15811740,502950,1144540,4208960,2428262,7018172,7757709,(-10185971),1458318,320514,22315377,24259310]⟩,⟨[Bfr256,Bfr1,Bfr15,Bfr31,Bfr2,Bfr66,Bfr25,Bfr4,Bfr90,Bfr101,Bfr103,Bfr294,Bfr170,Bfr299,Bfr91,Bfr252],[20,57693640,9346080,145576680,108850592,84428176,81464956,5029500,136850504,8731156,93508916,(-113523308),16527113,3205140,42089600,113523308]⟩,⟨[Bfr256,Bfr1,Bfr31,Bfr2,Bfr17,Bfr14,Bfr66,Bfr25,Bfr4,Bfr5,Bfr226,Bfr103,Bfr294,Bfr172,Bfr12,Bfr16],[20,57693640,145576680,108850592,39796064,64996088,84428176,81464956,5029500,42089600,48527220,93508916,(-113523308),16527113,9346080,3205140]⟩,⟨[Bfr256,Bfr1,Bfr15,Bfr2,Bfr66,Bfr5,Bfr238,Bfr185,Bfr294,Bfr126,Bfr173,Bfr310,Bfr70,Bfr92,Bfr312,Bfr188],[4,11538728,1869216,171170384,592644,8417920,1005900,131704192,38245112,103197764,(-6852873),641028,29116332,(-64785996),37239212,101582956]⟩,⟨[Bfr256,Bfr1,Bfr15,Bfr31,Bfr2,Bfr66,Bfr25,Bfr4,Bfr90,Bfr101,Bfr103,Bfr294,Bfr173,Bfr310,Bfr91,Bfr252],[20,57693640,9346080,145576680,108850592,84428176,81464956,5029500,136850504,8731156,93508916,(-113523308),16527113,3205140,42089600,113523308]⟩,⟨[Bfr256,Bfr1,Bfr42,Bfr17,Bfr14,Bfr66,Bfr4,Bfr226,Bfr313,Bfr190,Bfr126,Bfr191,Bfr12,Bfr314,Bfr229,Bfr315],[108,311545656,820144488,4270442992,286383272,16001388,14532420,219957388,147735420,1464319224,130161900,(-256977771),50468832,17307756,12626880,1817128380]⟩,⟨[Bfr256,Bfr1,Bfr31,Bfr2,Bfr66,Bfr238,Bfr226,Bfr185,Bfr313,Bfr294,Bfr126,Bfr191,Bfr12,Bfr314,Bfr229,Bfr208],[324,934636968,184517440,3788566608,48004164,43597260,659872164,4760501712,1780998832,4916124792,4871564996,(-858127833),151406496,51923268,37880640,572677644]⟩,⟨[Bfr256,Bfr1,Bfr17,Bfr14,Bfr66,Bfr27,Bfr294,Bfr190,Bfr126,Bfr191,Bfr12,Bfr314,Bfr29,Bfr316,Bfr317,Bfr315],[20,57693640,530771872,41311900,2963220,72790830,1712884,211871392,136963468,(-49352865),9346080,3205140,30701230,17877284,2514750,181331248]⟩,⟨[Bfr256,Bfr1,Bfr66,Bfr27,Bfr185,Bfr294,Bfr126,Bfr191,Bfr12,Bfr314,Bfr29,Bfr318,Bfr317,Bfr208,Bfr50,Bfr319],[124,357700568,18371964,451303146,516374108,2016711336,4861356412,(-794477063),57945696,19871868,190347626,1372307536,64440380,986106228,1558089968,97697860]⟩,⟨[Bfr256,Bfr1,Bfr31,Bfr2,Bfr66,Bfr27,Bfr294,Bfr126,Bfr191,Bfr12,Bfr314,Bfr29,Bfr318,Bfr208,Bfr50,Bfr320],[4,11538728,58231668,70649092,592644,14558166,13087156,52881852,(-4841073),1869216,641028,6140246,13087156,42203488,66918196,1005900]⟩,⟨[Bfr256,Bfr1,Bfr2,Bfr66,Bfr5,Bfr185,Bfr294,Bfr126,Bfr191,Bfr12,Bfr314,Bfr317,Bfr208,Bfr92,Bfr312,Bfr70],[4,11538728,180223484,592644,8417920,130698292,46292312,119292164,(-9870573),1869216,641028,502950,101582956,(-63780096),41262812,29116332]⟩,⟨[Bfr256,Bfr1,Bfr2,Bfr14,Bfr66,Bfr27,Bfr313,Bfr294,Bfr126,Bfr191,Bfr12,Bfr314,Bfr29,Bfr321,Bfr322,Bfr50],[36,103848552,219612898,40492494,5333796,131023494,197639934,507161808,464131740,(-88835157),16822944,5769252,55262214,92871986,4526550,785666750]⟩,⟨[Bfr256,Bfr1,Bfr31,Bfr17,Bfr66,Bfr27,Bfr185,Bfr313,Bfr294,Bfr126,Bfr191,Bfr12,Bfr314,Bfr29,Bfr323,Bfr324],[12,34616184,174574628,9510264,1777932,43674498,210264852,119613476,316756932,235182580,(-44700219),5607648,1923084,18420738,57171996,3017700]⟩,⟨[Bfr256,Bfr1,Bfr15,Bfr31,Bfr66,Bfr5,Bfr238,Bfr27,Bfr226,Bfr185,Bfr313,Bfr294,Bfr190,Bfr126,Bfr216,Bfr325],[12,34616184,5607648,107179328,1777932,11033976,3017700,14219784,19636476,12955536,29771156,72694692,42040644,106427380,20558619,1923084]⟩,⟨[Bfr256,Bfr1,Bfr15,Bfr31,Bfr66,Bfr5,Bfr238,Bfr27,Bfr226,Bfr185,Bfr313,Bfr294,Bfr190,Bfr126,Bfr264,Bfr218],[12,34616184,5607648,107179328,1777932,11033976,3017700,14219784,19636476,12955536,29771156,72694692,42040644,106427380,1923084,20558619]⟩,⟨[Bfr256,Bfr15,Bfr31,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr6,Bfr226,Bfr313,Bfr294,Bfr190,Bfr326,Bfr152,Bfr327],[42,19626768,350370364,276478740,107885295,101662533,10561950,88388160,265797864,190506450,44659336,(-56528442),26371119,(-132421702),(-121156644),6730794]⟩,⟨[Bfr256,Bfr15,Bfr31,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr6,Bfr226,Bfr313,Bfr294,Bfr190,Bfr153,Bfr154,Bfr327],[42,19626768,350370364,276478740,107885295,101662533,10561950,88388160,265797864,190506450,44659336,(-56528442),26371119,(-92036154),40385548,6730794]⟩]
private theorem Bfrk9:FQ.allOk 15 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr256,Bfr15,Bfr31,Bfr2,Bfr17,Bfr14,Bfr66,Bfr25,Bfr4,Bfr5,Bfr226,Bfr294,Bfr190,Bfr328,Bfr158,Bfr327],[6,2803824,43673004,45876868,38382200,6277136,15412185,14523219,1508850,12626880,14558166,(-20835302),16527113,1609294,17308092,961542]⟩]
private theorem Bfrk10:FQ.allOk 15 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr2,Bfr17,Bfr32,Bfr3,Bfr5,Bfr6,Bfr45,Bfr8,Bfr20,Bfr21,Bfr41,Bfr37,Bfr46],[300,741917100,115370700,28387200,3629008680,2861039620,2875649710,306905100,868472700,5603966020,2661608160,3898386410,325446155,42005400,2269184,33695574,2661608160]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr3,Bfr47,Bfr44,Bfr27,Bfr48,Bfr20,Bfr21,Bfr41,Bfr29,Bfr37,Bfr49,Bfr50,Bfr51],[300,741917100,115370700,28387200,306905100,483700260,3898386410,1096403400,2661608160,325446155,42005400,2269184,227930700,33695574,483700260,4935733200,3414967130]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr2,Bfr3,Bfr5,Bfr47,Bfr44,Bfr6,Bfr8,Bfr20,Bfr21,Bfr41,Bfr37,Bfr49,Bfr62],[300,741917100,115370700,28387200,753358970,306905100,868472700,1437824855,1430519810,2742926400,2467866600,325446155,42005400,2269184,33695574,1437824855,2661608160]⟩,⟨[Bfr94,Bfr15,Bfr16,Bfr42,Bfr2,Bfr43,Bfr66,Bfr25,Bfr4,Bfr5,Bfr6,Bfr40,Bfr95,Bfr96,Bfr97,Bfr98,Bfr99],[5,1922845,473120,67969920,27364538,5526283,11915614,17030699,1236645,14474545,5871492,14139424,12365285,50075664,700090,14246065,19665707]⟩,⟨[Bfr94,Bfr15,Bfr16,Bfr42,Bfr2,Bfr17,Bfr43,Bfr66,Bfr25,Bfr4,Bfr5,Bfr40,Bfr95,Bfr96,Bfr104,Bfr97,Bfr99],[20,7691380,1892480,271879680,132251856,37758752,64124344,59059308,79519648,4946580,57898180,48729040,49461140,154715248,14246065,2800360,112853384]⟩,⟨[Bfr100,Bfr1,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr6,Bfr101,Bfr103,Bfr110,Bfr12,Bfr111,Bfr115,Bfr113,Bfr116],[3,7419171,40781952,8552440,3216227,6285278,741987,8684727,2288152,24216220,38358793,(-1183331),1153707,283872,14106673,420054,14106673]⟩,⟨[Bfr100,Bfr1,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr6,Bfr101,Bfr103,Bfr110,Bfr120,Bfr118,Bfr13,Bfr119,Bfr116],[3,7419171,40781952,8552440,3216227,6285278,741987,8684727,2288152,24216220,38358793,(-1183331),14106673,1153707,283872,420054,14106673]⟩,⟨[Bfr100,Bfr1,Bfr42,Bfr24,Bfr66,Bfr25,Bfr4,Bfr27,Bfr101,Bfr103,Bfr110,Bfr124,Bfr118,Bfr122,Bfr123,Bfr116,Bfr125],[3,7419171,68991998,19657606,3216227,6285278,741987,8684727,4558614,94778885,(-1183331),28211696,1153707,283872,420054,28211696,28210046]⟩,⟨[Bfr100,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr27,Bfr7,Bfr110,Bfr147,Bfr148,Bfr149,Bfr150,Bfr151,Bfr116,Bfr152],[3,31752414,20660550,3216227,6285278,741987,2235462,6449265,9029538,(-1183331),12108110,1153707,283872,3502668,420054,3537849,(-7419171)]⟩,⟨[Bfr100,Bfr42,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr101,Bfr110,Bfr140,Bfr148,Bfr149,Bfr151,Bfr116,Bfr153,Bfr154,Bfr155],[3,40781952,5483389,3069051,741987,8684727,2288152,24216220,(-13753887),6285278,1153707,283872,420054,14106673,(-1029611),2473057,10568824]⟩,⟨[Bfr100,Bfr2,Bfr3,Bfr4,Bfr44,Bfr27,Bfr128,Bfr7,Bfr110,Bfr149,Bfr151,Bfr153,Bfr154,Bfr156,Bfr157,Bfr50,Bfr132],[3,47995905,3069051,741987,36227238,8684727,1950,4554714,(-13753887),283872,420054,(-1029611),2473057,1153707,2384142,49357332,18855834]⟩,⟨[Bfr100,Bfr42,Bfr17,Bfr66,Bfr25,Bfr4,Bfr5,Bfr110,Bfr149,Bfr151,Bfr153,Bfr154,Bfr156,Bfr157,Bfr72,Bfr70,Bfr133],[3,40781952,32210472,17322900,20391951,741987,8684727,27030015,283872,420054,(-1029611),2473057,1153707,2384142,42320019,21928068,5554233]⟩,⟨[Bfr100,Bfr42,Bfr66,Bfr25,Bfr4,Bfr5,Bfr44,Bfr110,Bfr149,Bfr151,Bfr153,Bfr154,Bfr156,Bfr157,Bfr50,Bfr70,Bfr134],[3,12568606,3216227,6285278,741987,8684727,28213346,(-1183331),283872,420054,(-1029611),2473057,1153707,2384142,24216220,21928068,36765786]⟩,⟨[Bfr100,Bfr42,Bfr2,Bfr3,Bfr4,Bfr84,Bfr128,Bfr110,Bfr149,Bfr151,Bfr153,Bfr154,Bfr156,Bfr157,Bfr50,Bfr135,Bfr91],[3,40781952,11768667,3069051,741987,18855834,21928068,5101947,283872,420054,(-1029611),2473057,1153707,2384142,49357332,40783902,8684727]⟩,⟨[Bfr100,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr110,Bfr149,Bfr151,Bfr153,Bfr154,Bfr156,Bfr157,Bfr92,Bfr70,Bfr139],[3,12568606,36765786,3216227,6285278,741987,8684727,(-1183331),283872,420054,(-1029611),2473057,1153707,2384142,24216220,21928068,28213346]⟩,⟨[Bfr100,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr5,Bfr27,Bfr7,Bfr102,Bfr110,Bfr147,Bfr148,Bfr149,Bfr151,Bfr116,Bfr158],[3,31752414,20660550,3216227,6285278,741987,2235462,6449265,9029538,3916503,(-1183331),12108110,1153707,283872,420054,3537849,3502668]⟩,⟨[Bfr94,Bfr1,Bfr16,Bfr42,Bfr17,Bfr66,Bfr4,Bfr5,Bfr27,Bfr40,Bfr96,Bfr165,Bfr166,Bfr167,Bfr168,Bfr12,Bfr169],[4,9892228,378496,35835396,13700826,32989012,989316,4983587,6596049,5348442,23687432,18540540,6591526,(-23888982),4685641,1538276,560072]⟩,⟨[Bfr94,Bfr1,Bfr15,Bfr16,Bfr42,Bfr2,Bfr17,Bfr66,Bfr4,Bfr5,Bfr27,Bfr40,Bfr96,Bfr165,Bfr167,Bfr170,Bfr171],[20,49461140,7691380,1892480,192360032,52732208,22363448,138578956,4946580,34805224,23092956,33333736,105254108,79519648,(-112853384),16836679,2800360]⟩,⟨[Bfr94,Bfr1,Bfr42,Bfr2,Bfr17,Bfr66,Bfr4,Bfr5,Bfr27,Bfr40,Bfr96,Bfr165,Bfr167,Bfr172,Bfr12,Bfr111,Bfr119],[20,49461140,192360032,52732208,22363448,138578956,4946580,34805224,23092956,33333736,105254108,79519648,(-112853384),16836679,7691380,1892480,2800360]⟩,⟨[Bfr94,Bfr1,Bfr15,Bfr42,Bfr17,Bfr66,Bfr4,Bfr5,Bfr6,Bfr40,Bfr96,Bfr165,Bfr167,Bfr173,Bfr13,Bfr174,Bfr175],[4,9892228,1538276,35835396,20292352,32989012,989316,11579636,6582480,11939968,36870484,18540540,(-30480508),4685641,378496,560072,13183052]⟩,⟨[Bfr94,Bfr1,Bfr15,Bfr42,Bfr2,Bfr66,Bfr25,Bfr4,Bfr90,Bfr96,Bfr167,Bfr173,Bfr13,Bfr174,Bfr50,Bfr91,Bfr177],[20,49461140,7691380,271879680,132251856,59059308,79519648,4946580,146187120,105254108,(-112853384),16836679,1892480,2800360,10970288,57898180,112853384]⟩,⟨[Bfr94,Bfr1,Bfr15,Bfr2,Bfr3,Bfr5,Bfr39,Bfr185,Bfr167,Bfr186,Bfr173,Bfr13,Bfr174,Bfr92,Bfr187,Bfr70,Bfr188],[4,9892228,1538276,85320644,4092068,11579636,989316,45919348,37012904,98116340,(-6563261),378496,560072,19890428,36023588,29237424,99305968]⟩,⟨[Bfr94,Bfr1,Bfr16,Bfr42,Bfr43,Bfr3,Bfr4,Bfr40,Bfr189,Bfr167,Bfr190,Bfr186,Bfr191,Bfr12,Bfr192,Bfr50,Bfr23],[108,267090156,10219392,784069150,52523854,110485836,9342078,205238636,597233852,1620786336,100190928,1503081628,(-297479523),41533452,15121944,1170861604,17369454]⟩,⟨[Bfr94,Bfr1,Bfr16,Bfr17,Bfr24,Bfr3,Bfr27,Bfr167,Bfr186,Bfr191,Bfr12,Bfr192,Bfr29,Bfr193,Bfr194,Bfr195,Bfr196],[12,29676684,1135488,1223032788,1228091684,12276204,43856136,664831368,1401934332,(-264601767),4614828,1680216,9117228,221613056,192370432,25084788,47201628]⟩,⟨[Bfr94,Bfr1,Bfr16,Bfr43,Bfr27,Bfr189,Bfr167,Bfr186,Bfr191,Bfr12,Bfr192,Bfr50,Bfr29,Bfr194,Bfr195,Bfr197,Bfr198],[1076,2661009332,101815424,6481552472,3932433528,705590208,3527251640,10712495556,(-2164530401),413796244,150659368,10742061456,817511444,6960768288,93126520,79872964,1100766292]⟩,⟨[Bfr94,Bfr1,Bfr16,Bfr42,Bfr43,Bfr3,Bfr27,Bfr189,Bfr167,Bfr186,Bfr191,Bfr12,Bfr192,Bfr50,Bfr29,Bfr197,Bfr199],[12,29676684,1135488,123367984,43856136,103207008,43856136,39759824,75423336,64078972,(-13753887),4614828,1680216,197429328,9117228,2967948,90930804]⟩,⟨[Bfr94,Bfr1,Bfr16,Bfr42,Bfr2,Bfr3,Bfr27,Bfr189,Bfr206,Bfr186,Bfr191,Bfr12,Bfr192,Bfr50,Bfr29,Bfr207,Bfr208],[20,49461140,1892480,150849684,46568020,20460340,73093560,8244300,54820592,306757828,(-47656045),7691380,2800360,378514680,15195380,2473290,102076112]⟩,⟨[Bfr94,Bfr1,Bfr16,Bfr17,Bfr24,Bfr3,Bfr27,Bfr185,Bfr189,Bfr167,Bfr186,Bfr191,Bfr12,Bfr192,Bfr29,Bfr209,Bfr210],[12,29676684,1135488,9413364,74977768,12276204,43856136,131864924,118242020,311533008,222369532,(-43433367),4614828,1680216,9117228,58032792,2967948]⟩,⟨[Bfr94,Bfr1,Bfr16,Bfr42,Bfr2,Bfr3,Bfr5,Bfr167,Bfr190,Bfr186,Bfr191,Bfr12,Bfr192,Bfr92,Bfr187,Bfr70,Bfr195],[12,29676684,1135488,163127808,48577400,12276204,34738908,35476328,99305968,143224252,(-28593627),4614828,1680216,(-199794544),20636588,87712272,1483974]⟩,⟨[Bfr94,Bfr1,Bfr15,Bfr16,Bfr42,Bfr17,Bfr3,Bfr5,Bfr39,Bfr27,Bfr40,Bfr189,Bfr167,Bfr190,Bfr186,Bfr216,Bfr217],[12,29676684,4614828,1135488,141261940,58744308,12276204,6082458,2967948,28656450,10133124,18897920,49528584,61510128,95737084,19689783,1680216]⟩,⟨[Bfr94,Bfr1,Bfr15,Bfr16,Bfr42,Bfr17,Bfr3,Bfr5,Bfr39,Bfr27,Bfr40,Bfr189,Bfr167,Bfr190,Bfr186,Bfr109,Bfr218],[12,29676684,4614828,1135488,141261940,58744308,12276204,6082458,2967948,28656450,10133124,18897920,49528584,61510128,95737084,1680216,19689783]⟩,⟨[Bfr94,Bfr15,Bfr16,Bfr42,Bfr2,Bfr66,Bfr4,Bfr5,Bfr27,Bfr40,Bfr189,Bfr165,Bfr167,Bfr190,Bfr219,Bfr220,Bfr221],[42,16151898,3974208,444389734,245456706,149587704,10387818,83154522,38431656,76709880,30280385,96277209,(-82145934),57295983,(-136331216),(-103868394),5880756]⟩]
private theorem Bfrk11:FQ.allOk 16 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr94,Bfr15,Bfr16,Bfr42,Bfr2,Bfr66,Bfr4,Bfr5,Bfr27,Bfr40,Bfr189,Bfr165,Bfr167,Bfr190,Bfr222,Bfr223,Bfr221],[42,16151898,3974208,444389734,245456706,149587704,10387818,83154522,38431656,76709880,30280385,96277209,(-82145934),57295983,(-101708418),34622798,5880756]⟩,⟨[Bfr94,Bfr15,Bfr16,Bfr42,Bfr2,Bfr66,Bfr4,Bfr5,Bfr27,Bfr40,Bfr189,Bfr165,Bfr167,Bfr190,Bfr224,Bfr158,Bfr221],[42,16151898,3974208,444389734,245456706,149587704,10387818,83154522,38431656,76709880,30280385,96277209,(-82145934),57295983,32462822,103868394,5880756]⟩,⟨[Bfr256,Bfr1,Bfr31,Bfr2,Bfr17,Bfr14,Bfr66,Bfr25,Bfr4,Bfr5,Bfr226,Bfr103,Bfr110,Bfr12,Bfr115,Bfr269,Bfr270],[20,57693640,145576680,108850592,39796064,64996088,84428176,81464956,5029500,42089600,48527220,93508916,66108452,9346080,28380827,3205140,28380827]⟩,⟨[Bfr256,Bfr1,Bfr31,Bfr2,Bfr17,Bfr14,Bfr66,Bfr25,Bfr4,Bfr5,Bfr226,Bfr103,Bfr110,Bfr120,Bfr118,Bfr16,Bfr270],[20,57693640,145576680,108850592,39796064,64996088,84428176,81464956,5029500,42089600,48527220,93508916,66108452,28380827,9346080,3205140,28380827]⟩,⟨[Bfr256,Bfr1,Bfr31,Bfr2,Bfr17,Bfr14,Bfr66,Bfr25,Bfr4,Bfr5,Bfr226,Bfr103,Bfr110,Bfr124,Bfr118,Bfr274,Bfr270],[20,57693640,145576680,108850592,39796064,64996088,84428176,81464956,5029500,42089600,48527220,93508916,66108452,28380827,9346080,3205140,28380827]⟩,⟨[Bfr256,Bfr1,Bfr31,Bfr66,Bfr4,Bfr90,Bfr226,Bfr103,Bfr185,Bfr110,Bfr124,Bfr118,Bfr274,Bfr116,Bfr276,Bfr50,Bfr229],[18,51924276,126475228,2666898,2422070,78411494,10522400,545790266,15066184,(-171318514),166493549,8411472,2884626,166493549,244053204,275543298,2104480]⟩,⟨[Bfr256,Bfr31,Bfr2,Bfr17,Bfr14,Bfr66,Bfr25,Bfr4,Bfr5,Bfr226,Bfr128,Bfr102,Bfr140,Bfr148,Bfr150,Bfr284,Bfr270],[18,131019012,90743820,9336844,59700098,46236555,43569657,4526550,37880640,31638310,18054282,51924276,26137947,8411472,114417162,2884626,22834602]⟩]
private theorem Bfrk12:FQ.allOk 16 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr94,Bfr1,Bfr42,Bfr2,Bfr43,Bfr66,Bfr25,Bfr4,Bfr6,Bfr27,Bfr40,Bfr96,Bfr110,Bfr12,Bfr111,Bfr112,Bfr113,Bfr114],[10,24730570,135939840,66125928,50941548,29529654,39759824,2473290,1260052,28949090,5485144,52627054,33673358,3845690,946240,14106673,1400180,14106673]⟩,⟨[Bfr94,Bfr1,Bfr42,Bfr2,Bfr43,Bfr66,Bfr25,Bfr4,Bfr6,Bfr27,Bfr40,Bfr96,Bfr110,Bfr117,Bfr118,Bfr13,Bfr119,Bfr114],[10,24730570,135939840,66125928,50941548,29529654,39759824,2473290,1260052,28949090,5485144,52627054,33673358,14106673,3845690,946240,1400180,14106673]⟩,⟨[Bfr94,Bfr1,Bfr42,Bfr2,Bfr43,Bfr66,Bfr25,Bfr4,Bfr6,Bfr27,Bfr40,Bfr96,Bfr110,Bfr121,Bfr118,Bfr122,Bfr123,Bfr114],[10,24730570,135939840,66125928,50941548,29529654,39759824,2473290,1260052,28949090,5485144,52627054,33673358,14106673,3845690,946240,1400180,14106673]⟩,⟨[Bfr94,Bfr42,Bfr2,Bfr17,Bfr43,Bfr66,Bfr25,Bfr4,Bfr5,Bfr40,Bfr7,Bfr95,Bfr140,Bfr141,Bfr142,Bfr143,Bfr144,Bfr114],[6,72308532,35973408,838204,16769204,7615785,13753887,1483974,17369454,11533588,9255372,14838342,8250933,2307414,567744,35308128,840108,7075698]⟩]
private theorem Bfrk13:FQ.allOk 17 Bfrc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointF32_0_63:Rules53 .f 32 ⟨18540540,17517523,-16452444,4584629,9010005,-13594034,-1700649,0,2473057,50,247329,2894909,-6022633,0,384569,94624,140018⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 0 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.pay.pos un ezr erz az hz.hw t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.so h.limit h.pay.pos ut ez t0 y0 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.limit ut erz t0 y0 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz t0 y0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.pay.pole.1 ut ezr erz t0 y0 d0x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz t0 y0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz t0 y0 d0x0 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.pay.pos h.pay.floor av ezr erz t0 y0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi av ezr erz t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.limit ut erz t0 y0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz t0 y0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.pay.pole.1 re ut ue erz t0 y0 d1x2 d1x3
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.pay.pole.1 un ay ezr t0 y0 d0x0 d1x3 d2x0
     ·rcases step53 p (62) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 1 ζ h.q.hc h.q.hL h.q.hX h.bi h.oddLimit re ut ar t0 y0 d0x0 d1x0 d1x3 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi ut ez erz t0 y0 d0x0 d1x0 d1x3 d3x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk3 0 h.q.he.1 h.q.hv.2 t0 d0x0 d1x3 d3x0 d4x0 d4x1 vr
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 h.oddLimit re un ezr t0 y0 d0x0 d1x3 d2x0 d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 14 ζ h.q.hc h.q.hL h.q.hX h.bi h.limit ut erz t0 y0 d0x0 d1x0 d1x3 d3x0 d4x0 d5x0
        ·rcases step53 p (88) with d6x0|d6x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk3 1 h.q.hv.1 ez t0 d0x0 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi ut ez erz t0 y0 d0x0 d1x0 d1x3 d5x0 d7x0
         ·rcases step53 k (9) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi re ut ez erz y0 d1x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi re ut erz y0 d0x0 d1x0 d4x0 d7x0
    ·rcases step53 a (2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 un ue ezr erz t0 y0 d1x3 d2x0
     ·rcases step53 k (8) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.limit ut ez erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·rcases step53 p (88) with d4x0|d4x0
       ·rcases step53 r (1) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi ut ez erz y0 d0x0 d1x0 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi ut ez erz y0 d0x0 d1x0 d1x3 d3x0 d5x0
       ·rcases step53 k (9) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit ut erz t0 y0 d1x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ezr erz y0 d0x0 d2x0 d5x0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk2 0 h.q.hv.1 ez kwz tf d0x0
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz y0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 y0 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos um uk y0 d0x0 d1x0 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos h.pay.pole.1 kz y0 d0x0 d1x0 d2x0 d2x5 ve
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 un av cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 23 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos un ut uv cm hg z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 23 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos un ut uv cm hg z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 24 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv cm gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk wax0 wax1 wax2 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.pay.pos ut uv hg hk wax0 wax1 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 25 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hk g0x0 wax1 wax2 wax3 d1x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 26 ζ h.q.hc h.q.hi h.bi h.pay.pos re ut ur ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 27 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 28 ζ h.q.hc h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 re hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d2x1
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 30 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av ue cm hs lmu xmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 g0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ue hk rv lmu xmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 9 ζ h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un uv hk hs lmu xmu y d0x0 d1x0 d1x1 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 10 ζ h.q.hi h.bi h.pay.pos re ut ur ue hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 11 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 12 ζ h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 re hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 13 ζ h.q.he.2 h.q.hi h.bi h.pay.pos uk ur hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0 d5x1
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 h.q.he.2 vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 14 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 15 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ue cm hk rv lmu xmu y d0x0 d1x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk3 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 16 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 18 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk8 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk2 1 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 21 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.pay.pos av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x1
     ·rcases step53 p (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 23 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi ut high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x2 d1x3 d2x0
      ·rcases step53 b (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 24 ζ h.q.hc h.q.hX h.q.ha ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x2 d1x3 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
     ·rcases step53 r (21) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk2 2 h.q.he.2 h.q.ha hg lm d0x0 d1x1 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 27 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 27 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x3
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x4 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5 d1x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk2 3 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d1x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk2 4 ie high.w2 d0x0 d0x1 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk2 4 ie high.w2 d0x0 d0x1 d1x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
theorem pointF32_1_63:Rules53 .f 32 ⟨17662273,17810434,-16729549,4841073,8981588,-13822061,-1702505,0,2884682,21100895,251475,2104480,-6676885,0,467304,0,160257⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk5 0 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.pay.pos av ezr erz t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.limit h.pay.pos ut ez t0 y0 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.limit ut erz t0 y0 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 9 ζ h.q.hc h.q.hL h.b0 h.limit h.pay.pole.1 re ut ez ezr erz t0 y0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 re ut erz t0 y0 d0x0 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 11 ζ h.q.hc h.q.hL h.b0 h.limit h.pay.pole.1 re ut ez ezr erz t0 y0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 12 ζ h.q.hc h.q.hL h.b0 h.limit h.pay.pole.1 re ut ez ezr erz t0 y0 d0x0 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.pay.pos h.pay.floor ezr erz t0 y0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 av ezr erz t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz t0 y0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 17 ζ h.q.hc h.q.hL h.q.hi h.b0 h.limit h.pay.pole.1 un ue ez ezr erz t0 y0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 18 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.pay.pole.1 ut av ue ezr erz t0 y0 d1x2 d1x3
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 0 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.b0 h.pay.pole.1 un ue ay ezr t0 y0 d0x0 d1x3 d2x0
     ·rcases step53 p (62) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 1 ζ h.q.hc h.q.hL h.b0 h.oddLimit re ut ar t0 y0 d0x0 d1x0 d1x3 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 19 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 ut ez erz t0 y0 d0x0 d1x0 d1x3 d3x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk3 0 h.q.he.1 h.q.hv.2 t0 d0x0 d1x3 d3x0 d4x0 d4x1 vr
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 2 ζ h.q.hc h.q.hL h.b0 h.pay.pole.1 h.oddLimit un ue ez ezr t0 y0 d0x0 d1x3 d2x0 d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 20 ζ h.q.hc h.q.hL h.b0 h.limit ut erz t0 y0 d0x0 d1x0 d1x3 d3x0 d4x0 d5x0
        ·rcases step53 p (88) with d6x0|d6x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk3 1 h.q.hv.1 ez t0 d0x0 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 21 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 ut ez erz t0 y0 d0x0 d1x0 d1x3 d5x0 d7x0
         ·rcases step53 k (9) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk5 1 ζ h.q.hc h.q.hL h.q.hi h.b0 re ut ez erz y0 d1x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 re ut erz y0 d0x0 d1x0 d4x0 d7x0
    ·rcases step53 a (2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 23 ζ h.q.hc h.q.hL h.q.hi h.b0 h.limit h.pay.pole.1 un ue ezr erz t0 y0 d1x3 d2x0
     ·rcases step53 k (8) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 24 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.limit ut ez erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·rcases step53 p (88) with d4x0|d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 25 ζ h.q.hc h.q.hL h.b0 h.pay.pole.1 un ez ezr t0 y0 d0x0 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 26 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.limit ut ez erz y0 d0x0 d1x0 d1x3 d3x0 d5x0
       ·rcases step53 k (9) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit ut erz t0 y0 d1x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.limit ut ez erz y0 d0x0 d1x0 d2x0 d5x0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk2 0 h.q.hv.1 ez kwz tf d0x0
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk5 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz y0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk5 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos y0 d0x0 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk5 4 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.pay.pos h.pay.pole.1 y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ay y0 d1x0 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk5 5 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos h.pay.pole.1 kwz y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk5 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ez tf y0 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 tf y0 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 tf y0 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 tf y0 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 tf y0 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk6 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 tf y0 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 2 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk7 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.pay.pos uk y0 d0x0 d1x0 d2x0 d3x0 d3x2 d4x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk5 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos h.pay.pole.1 tf y0 d2x0 d2x3 d2x5 ve d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk5 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos h.pay.pole.1 kz tf y0 d2x0 d2x5 ve d3x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk7 1 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 5 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk7 1 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv cm hg ie z0x0 z0x1 d1x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk7 2 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 6 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.pay.pos h.pay.pole.1 av cm hg ie ef hw z0x1 d0x0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d0x0
    ·rcases step53 w (10) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 9 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.pos ut hg hk wax0 wax1 wax3 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 5 ζ h.q.hc h.q.he.1 h.b0 h.pay.pos um av hg ie hk wax0 wax1 wax3 d0x0 d1x0 d2x0 d3x2
      ·have vr:=hv d2x0
       rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk2 5 h.q.he.2 h.q.hv.2 hg wax0 d0x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk7 3 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 ie hk g0x0 wax1 wax3 d1x0 d2x0 d2x5 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk7 4 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos um ut ie hs g0x0 wax1 wax3 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk7 5 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ur ue ie hk g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 6 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av ur cm hs lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 g0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 10 ζ h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ur ie hk rv lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 11 ζ h.q.he.1 h.q.hi h.b0 h.pay.pos ut uv ie hk hs lmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 12 ζ h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ur ue ie hk y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 13 ζ h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ur ue cm ie hk lmu y d0x0 d1x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk3 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 14 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk3 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 15 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos un ut av hg la high.eq wax0 wax1 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um uv hg high.eq wax0 wax1 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 17 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk4 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk7 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk7 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d1x0 d2x0 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk2 1 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 18 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax2 d1x0 d2x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um uv hg high.eq wax0 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 20 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.pay.pos av lm high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 21 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.floor av ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 22 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (79) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 23 ζ h.q.hc h.b0 ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 24 ζ h.q.hc h.q.he.1 h.q.hi h.b0 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 25 ζ h.q.hc h.q.hi h.b0 h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 26 ζ h.q.hc h.q.hi h.q.ha h.b0 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk2 6 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 27 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 27 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 28 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 29 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 30 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 31 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPointF3263
