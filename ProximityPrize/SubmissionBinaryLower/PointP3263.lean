import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18466838 (.sub (.v 0) (.v 1))) (.mul 17542103 (.v 1))) (.mul (-16475698) (.v 2))) (.mul 4516708 (.v 3))) (.mul 9097062 (.sub (.v 4) (.v 5)))) (.mul (-13613170) (.v 6))) (.mul (-4528209) (.sub (.v 7) (.v 5)))) (.mul 1628981 (.v 8))) (.mul 247677 (.v 9))) (.mul 1459597 (.v 10))) (.mul 139923 (.v 11))) (.mul 148368 (.v 12))) (.mul 460435 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr5:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.mul 0 (.k 32)) (.v 13)
private noncomputable def fr16:FQ.R:=.le (.neg (.k 32)) (.v 11)
private noncomputable def fr17:FQ.R:=.le (.mul (-2) (.k 32)) (.v 12)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr21:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr22:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fr23:FQ.R:=.le (.mul (-3) (.k 32)) (.v 13)
private noncomputable def fr24:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr25:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr26:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr27:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr28:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr29:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr30:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr31:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr32:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr33:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr34:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr35:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr36:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr37:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr39:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr40:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr41:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr42:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr43:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr44:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr45:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr46:FQ.R:=.le (.v 9) (.k 62)
private noncomputable def fr47:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr48:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr49:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr51:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr52:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr53:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr54:FQ.R:=.le (.v 14) (.k 2)
private noncomputable def fr55:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fr56:FQ.R:=.le (.add (.k 62) (.k 1)) (.v 9)
private noncomputable def fr57:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 14)
private noncomputable def fr58:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr59:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr60:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 1))) (.add (.sub (.v 3) (.v 5)) (.v 0))
private noncomputable def fr61:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 32)
private noncomputable def fr62:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 40 (.v 3))) (.mul 10 (.v 7))) (.k 2)) (.mul 3 (.add (.add (.v 6) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr63:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 7)
private noncomputable def fr64:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr65:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr66:FQ.R:=.le (.v 6) (.k 88)
private noncomputable def fr67:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 9)
private noncomputable def fr68:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 4)
private noncomputable def fr69:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def fr70:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def fr71:FQ.R:=.le (.v 9) (.k 87)
private noncomputable def fr72:FQ.R:=.le (.v 9) (.k 86)
private noncomputable def fr73:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr74:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 9)
private noncomputable def fr75:FQ.R:=.le (.v 9) (.k 88)
private noncomputable def fr76:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 9)
private noncomputable def fr77:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr78:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr79:FQ.R:=.le (.mul (-6) (.k 32)) (.v 13)
private noncomputable def fr80:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr81:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr82:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr83:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr84:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fr85:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def fr86:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def fr87:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def fr88:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr89:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18466838 (.sub (.v 0) (.v 1))) (.mul 17542103 (.v 1))) (.mul (-16475698) (.v 2))) (.mul 4516708 (.v 3))) (.mul 9097062 (.sub (.v 4) (.v 5)))) (.mul (-13613170) (.v 6))) (.mul (-4528209) (.sub (.v 7) (.v 5)))) (.mul 1628981 (.v 8))) (.mul 24761639 (.v 6))) (.mul 247677 (.v 9))) (.mul 1459597 (.v 10))) (.mul (-3767358) (.v 14))) (.mul 139923 (.v 11))) (.mul 148368 (.v 12))) (.mul 460435 (.v 13))) (.k 0)
private noncomputable def fr90:FQ.R:=.le (.sub (.v 14) (.k 32)) (.v 8)
private noncomputable def fr91:FQ.R:=.le (.k 32) (.v 14)
private noncomputable def fr92:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr93:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr94:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fr95:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def fr96:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr97:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18466838 (.sub (.v 0) (.v 1))) (.mul 17542103 (.v 1))) (.mul (-16475698) (.v 2))) (.mul 4516708 (.v 3))) (.mul 9097062 (.sub (.v 4) (.v 5)))) (.mul (-13613170) (.v 6))) (.mul (-4528209) (.sub (.v 7) (.v 5)))) (.mul 1628981 (.v 8))) (.mul 24761639 (.v 6))) (.mul 247677 (.v 9))) (.mul 1459597 (.v 10))) (.mul (-3767358) (.v 15))) (.mul 139923 (.v 11))) (.mul 148368 (.v 12))) (.mul 460435 (.v 13))) (.k 0)
private noncomputable def fr98:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 8)
private noncomputable def fr99:FQ.R:=.le (.k 32) (.v 15)
private noncomputable def fr100:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr101:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr102:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr103:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def fr104:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr105:FQ.R:=.le (.mul 3 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr106:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr107:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def fr108:FQ.R:=.le (.mul (-4) (.k 32)) (.v 13)
private noncomputable def fr109:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr110:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def fr111:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr112:FQ.R:=.le (.v 16) (.mul 2 (.k 32))
private noncomputable def fr113:FQ.R:=.le (.mul 2 (.k 32)) (.v 11)
private noncomputable def fr114:FQ.R:=.le (.mul 1 (.k 32)) (.v 13)
private noncomputable def fr115:FQ.R:=.le (.v 15) (.mul 2 (.k 32))
private noncomputable def fr116:FQ.R:=.le (.v 16) (.mul 3 (.k 32))
private noncomputable def fr117:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def fr118:FQ.R:=.le (.mul 6 (.k 32)) (.v 13)
private noncomputable def fr119:FQ.R:=.le (.v 15) (.mul 3 (.k 32))
private noncomputable def fr120:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr121:FQ.R:=.eq (.v 14) (.k 32)
private noncomputable def fr122:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def fr123:FQ.R:=.le (.mul 3 (.k 32)) (.v 12)
private noncomputable def fr124:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 11)
private noncomputable def fr125:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 32))) (.v 12)
private noncomputable def fr126:FQ.R:=.le (.mul 2 (.k 32)) (.v 15)
private noncomputable def fr127:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def fr128:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr129:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 11)
private noncomputable def fr130:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 32))) (.v 12)
private noncomputable def fr131:FQ.R:=.le (.mul 2 (.k 32)) (.v 14)
private noncomputable def fr132:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 15))) (.v 13)
private noncomputable def fr133:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr134:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def fr135:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr136:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr137:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 32))
private noncomputable def fr138:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 32))
private noncomputable def fr139:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr140:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def fr141:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def fr142:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def fr143:FQ.R:=.le (.v 4) (.k 25)
private noncomputable def fr144:FQ.R:=.eq (.v 15) (.k 32)
private noncomputable def fr145:FQ.R:=.le (.add (.k 25) (.k 1)) (.v 4)
private noncomputable def fr146:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def fr147:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr148:FQ.R:=.le (.v 3) (.k 19)
private noncomputable def fr149:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def fr150:FQ.R:=.le (.add (.k 19) (.k 1)) (.v 3)
private noncomputable def fr151:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr152:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def fr153:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr154:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr155:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def fr156:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr157:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 32))
private noncomputable def fr158:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def fr159:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr160:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def fr161:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr162:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fr163:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def fr164:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fr165:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr166:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr167:FQ.R:=.le (.v 7) (.k 42)
private noncomputable def fr168:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def fr169:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def fr170:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr171:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fr172:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr173:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr174:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def fr175:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def fr176:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)))) (.mul 2 (.v 9))
private noncomputable def fr177:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr178:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr179:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr180:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fr181:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr182:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr183:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 6))
private noncomputable def fr184:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr186:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 1))
private noncomputable def fr187:FQ.R:=.eq (.v 8) (.k 32)
private noncomputable def fr188:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 4)))
private noncomputable def fr189:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 0)) (.mul 4 (.v 4))) (.v 7)) (.v 3))) (.mul 18 (.v 6))) (.mul 10 (.v 2))) (.v 5)
private noncomputable def fr190:FQ.R:=.le (.sub (.v 6) (.mul 2 (.v 2))) (.mul 4 (.k 6))
private noncomputable def fr191:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr192:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 1) (.v 3))
private noncomputable def fr193:FQ.R:=.le (.v 5) (.k 94)
private noncomputable def fr194:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr195:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr196:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fr197:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr198:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr199:FQ.R:=.le (.v 3) (.k 34)
private noncomputable def fr200:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 32))
private noncomputable def fr201:FQ.R:=.le (.v 9) (.k 94)
private noncomputable def fr202:FQ.R:=.le (.add (.k 34) (.k 1)) (.v 3)
private noncomputable def fr203:FQ.R:=.le (.add (.k 94) (.k 1)) (.v 9)
private noncomputable def fr204:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr205:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def fr206:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr207:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr208:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr209:FQ.R:=.le (.v 2) (.k 22)
private noncomputable def fr210:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 5))
private noncomputable def fr211:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fr212:FQ.R:=.le (.v 1) (.k 25)
private noncomputable def fr213:FQ.R:=.le (.mul 4 (.add (.k 5) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr214:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr215:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr216:FQ.R:=.eq (.v 6) (.k 32)
private noncomputable def fr217:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr218:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr219:FQ.R:=.le (.v 2) (.k 34)
private noncomputable def fr220:FQ.R:=.le (.add (.k 25) (.k 1)) (.v 10)
private noncomputable def fr221:FQ.R:=.le (.mul 4 (.add (.k 6) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr222:FQ.R:=.le (.mul 4 (.add (.k 6) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr223:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr224:FQ.R:=.le (.v 9) (.k 239)
private noncomputable def fr225:FQ.R:=.le (.add (.k 239) (.k 1)) (.v 9)
private noncomputable def fr226:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr227:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr228:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr229:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr230:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr231:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr232:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr233:FQ.R:=.eq (.v 15) (.mul 2 (.k 32))
private noncomputable def fr234:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr235:FQ.R:=.eq (.v 15) (.mul 3 (.k 32))
private noncomputable def fr236:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr237:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 32))
private noncomputable def fr238:FQ.R:=.le (.mul 17 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr239:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def fr240:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 19181473 (.sub (.v 0) (.v 1))) (.mul 17303765 (.v 1))) (.mul (-16250221) (.v 2))) (.mul 4554853 (.v 3))) (.mul 8873374 (.sub (.v 4) (.v 5)))) (.mul (-13427627) (.v 6))) (.mul (-4021337) (.sub (.v 7) (.v 5)))) (.mul 625702 (.v 8))) (.mul 244304 (.v 9))) (.mul 2232034 (.v 10))) (.mul 701408 (.v 14))) (.mul 44617 (.v 11))) (.mul 101233 (.v 12))) (.mul 523679 (.v 13))) (.k 0)
private noncomputable def fr241:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 19181473 (.sub (.v 0) (.v 1))) (.mul 17303765 (.v 1))) (.mul (-16250221) (.v 2))) (.mul 4554853 (.v 3))) (.mul 8873374 (.sub (.v 4) (.v 5)))) (.mul (-13427627) (.v 6))) (.mul (-4021337) (.sub (.v 7) (.v 5)))) (.mul 625702 (.v 8))) (.mul 244304 (.v 9))) (.mul 2232034 (.v 10))) (.mul 701408 (.v 15))) (.mul 44617 (.v 11))) (.mul 101233 (.v 12))) (.mul 523679 (.v 13))) (.k 0)
private noncomputable def fr242:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr243:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr244:FQ.R:=.le (.v 6) (.k 62)
private noncomputable def fr245:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr246:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr247:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 19181473 (.sub (.v 0) (.v 1))) (.mul 17303765 (.v 1))) (.mul (-16250221) (.v 2))) (.mul 4554853 (.v 3))) (.mul 8873374 (.sub (.v 4) (.v 5)))) (.mul (-13427627) (.v 6))) (.mul (-4021337) (.sub (.v 7) (.v 5)))) (.mul 625702 (.v 8))) (.mul 244304 (.v 9))) (.mul 2232034 (.v 10))) (.mul 701408 (.v 16))) (.mul 44617 (.v 11))) (.mul 101233 (.v 12))) (.mul 523679 (.v 13))) (.k 0)
private noncomputable def fr248:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr249:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr250:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.k 32))
private noncomputable def fr251:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 7))
private noncomputable def fr252:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.neg (.k 3)))
private noncomputable def fr253:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr254:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr255:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr256:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr257:FQ.R:=.le (.mul 32 (.add (.neg (.k 3)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr258:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr259:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def fr260:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def fr261:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr262:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr263:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr264:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr265:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr266:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr267:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr268:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr269:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 19181473 (.sub (.v 0) (.v 1))) (.mul 17303765 (.v 1))) (.mul (-16250221) (.v 2))) (.mul 4554853 (.v 3))) (.mul 8873374 (.sub (.v 4) (.v 5)))) (.mul (-13427627) (.v 6))) (.mul (-4021337) (.sub (.v 7) (.v 5)))) (.mul 625702 (.v 8))) (.mul 50 (.v 6))) (.mul 244304 (.v 9))) (.mul 2232034 (.v 10))) (.mul (-3624190) (.v 14))) (.mul 701408 (.v 15))) (.mul 44617 (.v 11))) (.mul 101233 (.v 12))) (.mul 523679 (.v 13))) (.k 0)
private noncomputable def fr270:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr271:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 19181473 (.sub (.v 0) (.v 1))) (.mul 17303765 (.v 1))) (.mul (-16250221) (.v 2))) (.mul 4554853 (.v 3))) (.mul 8873374 (.sub (.v 4) (.v 5)))) (.mul (-13427627) (.v 6))) (.mul (-4021337) (.sub (.v 7) (.v 5)))) (.mul 625702 (.v 8))) (.mul 50 (.v 6))) (.mul 244304 (.v 9))) (.mul 2232034 (.v 10))) (.mul (-3624190) (.v 15))) (.mul 701408 (.v 16))) (.mul 44617 (.v 11))) (.mul 101233 (.v 12))) (.mul 523679 (.v 13))) (.k 0)
private noncomputable def fr272:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr273:FQ.R:=.le (.v 3) (.k 16)
private noncomputable def fr274:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 3)
private noncomputable def fr275:FQ.R:=.le (.k 32) (.v 4)
private noncomputable def fr276:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 32))
private noncomputable def fr277:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 3)) (.add (.v 2) (.v 1))
private noncomputable def fr278:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fr279:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr280:FQ.R:=.le (.v 1) (.k 33)
private noncomputable def fr281:FQ.R:=.le (.add (.k 33) (.k 1)) (.v 4)
private noncomputable def fr282:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 19181473 (.sub (.v 0) (.v 1))) (.mul 17303765 (.v 1))) (.mul (-16250221) (.v 2))) (.mul 4554853 (.v 3))) (.mul 8873374 (.sub (.v 4) (.v 5)))) (.mul (-13427627) (.v 6))) (.mul (-4021337) (.sub (.v 7) (.v 5)))) (.mul 625702 (.v 8))) (.mul 50 (.v 6))) (.mul 244304 (.v 9))) (.mul 2232034 (.v 10))) (.mul (-3624190) (.v 15))) (.mul 701408 (.v 17))) (.mul 44617 (.v 11))) (.mul 101233 (.v 12))) (.mul 523679 (.v 13))) (.k 0)
private noncomputable def fr283:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr284:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 19181473 (.sub (.v 0) (.v 1))) (.mul 17303765 (.v 1))) (.mul (-16250221) (.v 2))) (.mul 4554853 (.v 3))) (.mul 8873374 (.sub (.v 4) (.v 5)))) (.mul (-13427627) (.v 6))) (.mul (-4021337) (.sub (.v 7) (.v 5)))) (.mul 625702 (.v 8))) (.mul 50 (.v 6))) (.mul 244304 (.v 9))) (.mul 2232034 (.v 10))) (.mul (-3624190) (.v 14))) (.mul 701408 (.v 16))) (.mul 44617 (.v 11))) (.mul 101233 (.v 12))) (.mul 523679 (.v 13))) (.k 0)
private noncomputable def fr285:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr286:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr287:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr288:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr289:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr290:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 32))
private noncomputable def fr291:FQ.R:=.le (.v 4) (.k 31)
private noncomputable def fr292:FQ.R:=.le (.add (.k 31) (.k 1)) (.v 4)
private noncomputable def fr293:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def fr294:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 12))
private noncomputable def fr295:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr296:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def fr297:FQ.R:=.le (.v 9) (.k 213)
private noncomputable def fr298:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 9)
private noncomputable def fr299:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr300:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr301:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr302:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def fr303:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr304:FQ.R:=.le (.v 9) (.k 209)
private noncomputable def fr305:FQ.R:=.le (.v 14) (.k 3)
private noncomputable def fr306:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 14)
private noncomputable def fr307:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr308:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def fr309:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 7 (.k 32))
private noncomputable def fr310:FQ.R:=.le (.add (.k 34) (.k 1)) (.v 0)
private noncomputable def fr311:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 10))
private noncomputable def fr312:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def fr313:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr314:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr315:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr316:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr317:FQ.R:=.le (.sub (.v 3) (.v 4)) (.v 3)
private noncomputable def fr318:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 1))
private noncomputable def fr319:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 7 (.k 32))
private noncomputable def fr320:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr321:FQ.R:=.le (.v 1) (.k 22)
private noncomputable def fr322:FQ.R:=.le (.add (.k 209) (.k 1)) (.v 9)
private noncomputable def fr323:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr324:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 32))
private noncomputable def fr325:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 32))
private noncomputable def fr326:FQ.R:=.le (.mul 11 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr327:FQ.R:=.eq (.v 5) (.mul 3 (.k 32))
private noncomputable def fr328:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 31))
private noncomputable def fr329:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 19181473 (.sub (.v 0) (.v 1))) (.mul 17303765 (.v 1))) (.mul (-16250221) (.v 2))) (.mul 4554853 (.v 3))) (.mul 8873374 (.sub (.v 4) (.v 5)))) (.mul (-13427627) (.v 6))) (.mul (-4021337) (.sub (.v 7) (.v 5)))) (.mul 625702 (.v 8))) (.mul 50 (.v 6))) (.mul 244304 (.v 9))) (.mul 2232034 (.v 10))) (.mul (-3624190) (.v 16))) (.mul 701408 (.v 17))) (.mul 44617 (.v 11))) (.mul 101233 (.v 12))) (.mul 523679 (.v 13))) (.k 0)
private noncomputable def fr330:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 14)) (.v 4))
private noncomputable def fr331:FQ.R:=.eq (.v 16) (.mul 3 (.k 32))
private noncomputable def fr332:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr333:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 32))
private noncomputable def fr334:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr335:FQ.R:=.eq (.v 14) (.mul 3 (.k 32))
private noncomputable def fr336:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr337:FQ.R:=.le (.v 4) (.k 64)
private noncomputable def fr338:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 4)
private noncomputable def fr339:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr340:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 7)) (.v 4))
private noncomputable def fr341:FQ.R:=.eq (.v 9) (.mul 3 (.k 32))
private noncomputable def fr342:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 16 (.k 32))
private noncomputable def fr343:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr344:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 0))
private noncomputable def fr345:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr346:FQ.R:=.le (.v 3) (.k 64)
private noncomputable def fr347:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 3)
private noncomputable def fr348:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr349:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr350:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def fr351:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 4))
private noncomputable def fr352:FQ.R:=.eq (.v 8) (.mul 3 (.k 32))
private noncomputable def fr353:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 16 (.k 32))
private noncomputable def fr354:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def fr355:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fr356:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr357:FQ.R:=.eq (.v 6) (.mul 3 (.k 32))
private noncomputable def fr358:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 32))
private noncomputable def fr359:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr268,fr253],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr195,fr196,fr197],[1,1,1]⟩,⟨[fr211,fr212,fr213],[2,1,1]⟩,⟨[fr2,fr222,fr223],[2,1,1]⟩,⟨[fr253,fr254,fr255],[2,1,1]⟩,⟨[fr262,fr263,fr264],[1,1,1]⟩,⟨[fr288,fr268,fr197],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr275,fr276,fr277,fr278,fr279,fr280],[12,1,6,(-6),2,10]⟩,⟨[fr3,fr58,fr286,fr64,fr253,fr265],[4,1,1,1,3,2]⟩]
private theorem frk2:FQ.allOk 5 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr58,fr204,fr205,fr206,fr207,fr208,fr209],[3,2,4,1,1,3,6]⟩,⟨[fr65,fr2,fr228,fr229,fr230,fr231],[2,1,1,1,(-3),1]⟩,⟨[fr58,fr59,fr249,fr250,fr251],[4,4,4,1,4]⟩,⟨[fr307,fr19,fr205,fr308,fr309,fr310,fr311],[8,4,8,(-4),1,4,8]⟩,⟨[fr317,fr205,fr318,fr319,fr310,fr320,fr321],[4,8,(-4),1,4,4,8]⟩,⟨[fr65,fr58,fr204,fr19,fr207,fr327,fr328],[5,3,3,3,1,(-4),6]⟩]
private theorem frk3:FQ.allOk 6 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr58,fr204,fr214,fr215,fr216,fr217,fr218,fr219],[20,8,12,4,16,5,4,20]⟩,⟨[fr65,fr204,fr356,fr228,fr357,fr230,fr231,fr358],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem frk4:FQ.allOk 7 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr58,fr59,fr60,fr61,fr62,fr63,fr64,fr65,fr66],[273,153,60,(-10),1,15,218,60,3]⟩,⟨[fr3,fr40,fr18,fr58,fr133,fr134,fr135,fr136,fr137],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr40,fr18,fr58,fr133,fr134,fr135,fr136,fr138],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr19,fr204,fr61,fr62,fr243,fr244,fr230,fr245,fr246],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[fr3,fr40,fr18,fr58,fr133,fr134,fr136,fr290,fr291],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr3,fr40,fr58,fr133,fr134,fr135,fr136,fr290,fr293],[14,6,2,2,2,5,(-1),1,1]⟩,⟨[fr73,fr300,fr301,fr302,fr217,fr303,fr223,fr219],[14,4,12,8,3,6,6,12]⟩,⟨[fr2,fr312,fr313,fr302,fr314,fr229,fr223,fr315,fr316],[8,6,3,6,1,3,4,6,9]⟩,⟨[fr58,fr312,fr206,fr348,fr313,fr315,fr349],[3,1,3,1,2,1,2]⟩]
private theorem frk5:FQ.allOk 8 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr77,fr3,fr40,fr153,fr58,fr154,fr155,fr156,fr157,fr158],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr3,fr153,fr58,fr154,fr155,fr159,fr156,fr157,fr160,fr161],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fr185,fr186,fr187,fr188,fr189,fr190,fr191,fr192,fr193,fr194],[105,60,120,10,1,18,26,100,1,55]⟩,⟨[fr3,fr58,fr133,fr350,fr351,fr352,fr353,fr354,fr346,fr253],[32,8,8,4,(-4),(-8),(-1),4,20,24]⟩]
private theorem frk6:FQ.allOk 9 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr3,fr58,fr154,fr339,fr340,fr341,fr342,fr343,fr344,fr345,fr346],[40,16,16,28,28,56,(-11),72,28,24,76]⟩]
private theorem frk7:FQ.allOk 10 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,1628981,3928213,1612696,120,924735,247677,1459597,120,4568973,9044197,(-4516228),139923,148368,460435]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr15],[1,1628981,3928213,1612696,120,924735,247677,1459597,120,4568973,9044197,(-4516228),139923,148368,460435]⟩,⟨[fr0,fr1,fr16,fr17,fr2,fr3,fr5,fr36,fr28,fr10,fr22,fr23,fr30,fr50,fr67],[2,3257962,279846,296736,16994372,3228272,1849470,9137706,4568853,18089834,(-2258354),920870,1649659,1200,495354]⟩,⟨[fr0,fr1,fr16,fr17,fr45,fr2,fr5,fr28,fr10,fr22,fr23,fr30,fr70,fr74,fr68],[2,3257962,279846,296736,10750642,18608508,1849470,4568853,16475698,(-1854820),920870,1649659,1614136,495354,9137706]⟩,⟨[fr0,fr1,fr16,fr17,fr45,fr2,fr5,fr7,fr8,fr21,fr22,fr23,fr70,fr73,fr67],[4,6515924,559692,593472,21501284,70168412,3698940,5838388,47627380,32951396,4528209,1841740,36179668,14675984,990708]⟩,⟨[fr0,fr1,fr16,fr17,fr45,fr2,fr5,fr28,fr10,fr22,fr23,fr30,fr70,fr76,fr68],[2,3257962,279846,296736,10750642,18608508,1849470,4568853,16475698,(-1854820),920870,1649659,1614136,495354,9137706]⟩,⟨[fr0,fr1,fr16,fr45,fr2,fr5,fr6,fr28,fr81,fr29,fr82,fr83,fr84,fr85,fr86],[2,3257962,279846,23855976,11227030,1849470,495354,2919194,3299318,3370364,14790516,9137706,4548531,296736,920870]⟩,⟨[fr0,fr1,fr16,fr17,fr45,fr2,fr5,fr6,fr28,fr81,fr29,fr82,fr83,fr84,fr15],[2,3257962,279846,296736,23855976,11227030,1849470,495354,2919194,3299318,3370364,14790516,9137706,4548531,920870]⟩,⟨[fr0,fr1,fr16,fr17,fr45,fr2,fr5,fr6,fr28,fr81,fr29,fr82,fr83,fr87,fr88],[2,3257962,279846,296736,23855976,11227030,1849470,495354,2919194,3299318,3370364,14790516,9137706,3627661,920870]⟩]
private theorem frk8:FQ.allOk 14 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr16,fr17,fr18,fr3,fr19,fr20,fr5,fr6,fr21,fr10,fr22,fr23,fr24,fr25],[774,1260831294,108300402,114836832,2847934413,13258491968,565211934,379186883,715744890,128939327,1454332756,11551008354,(-1632356764),356376690,65373528,62762671]⟩,⟨[fr0,fr1,fr16,fr17,fr18,fr3,fr26,fr27,fr6,fr28,fr29,fr22,fr23,fr24,fr30,fr31],[2,3257962,279846,296736,190154102,186333338,1849470,72970892,495354,4568853,211886854,(-31936915),920870,5493588,1649659,78464480]⟩,⟨[fr0,fr1,fr16,fr17,fr18,fr3,fr5,fr27,fr6,fr28,fr10,fr22,fr23,fr24,fr30,fr32],[768,1251057408,107460864,113946624,2246794107,10115689436,710196480,869022258,15318482,1754439552,12259000020,(-1752625230),353614080,5465012,633469056,87448727]⟩,⟨[fr0,fr1,fr16,fr17,fr3,fr5,fr27,fr7,fr8,fr29,fr21,fr10,fr22,fr23,fr24,fr33],[106,172671986,14831838,15727008,881921734,98021910,385977307,154717282,452981926,110719262,468640172,790173058,(-266619818),48806110,7829123,13126881]⟩,⟨[fr0,fr1,fr16,fr17,fr18,fr3,fr19,fr5,fr28,fr29,fr10,fr22,fr23,fr30,fr34,fr35],[2,3257962,279846,296736,370561,18927264,469011,1849470,4568853,838372,25520144,(-4735124),920870,1649659,3715155,247677]⟩,⟨[fr0,fr1,fr16,fr17,fr5,fr27,fr36,fr28,fr29,fr21,fr10,fr22,fr23,fr24,fr30,fr37],[106,172671986,14831838,15727008,98021910,1029937507,102881762,163696119,762109772,78453090,413704018,(-291387518),48806110,20212973,8978837,13126881]⟩,⟨[fr0,fr1,fr16,fr17,fr3,fr5,fr27,fr7,fr28,fr29,fr21,fr10,fr22,fr23,fr24,fr38],[106,172671986,14831838,15727008,401428354,98021910,906099007,108763545,45953737,581305562,196195472,587077918,(-276526898),48806110,12782663,13126881]⟩,⟨[fr0,fr1,fr16,fr17,fr18,fr3,fr19,fr20,fr5,fr6,fr39,fr21,fr10,fr22,fr23,fr25],[774,1260831294,108300402,114836832,2847934413,13258491968,565211934,379186883,715744890,63565799,65373528,1454332756,11551008354,(-1632356764),356376690,62762671]⟩,⟨[fr0,fr1,fr16,fr17,fr18,fr3,fr40,fr5,fr41,fr21,fr10,fr42,fr22,fr23,fr43,fr25],[54,87964974,7555842,8011872,212070940,1216581093,262663533,49935690,23014812,66942858,843352362,43857978,(-134749358),24863490,2998589,4378791]⟩,⟨[fr0,fr1,fr16,fr17,fr2,fr5,fr27,fr7,fr8,fr44,fr29,fr21,fr22,fr23,fr43,fr31],[4,6515924,559692,593472,32849344,3698940,51040288,5838388,3194212,4732960,44433168,8368332,(-21817525),1841740,330236,55993828]⟩,⟨[fr0,fr1,fr16,fr17,fr18,fr3,fr5,fr27,fr6,fr28,fr10,fr22,fr23,fr43,fr30,fr32],[240,390955440,33581520,35608320,698158585,3163836660,221936400,256565070,3445170,548262360,3827277900,(-547085450),110504400,780716,197959080,26827581]⟩,⟨[fr0,fr1,fr16,fr17,fr45,fr2,fr3,fr5,fr27,fr7,fr8,fr21,fr10,fr22,fr23,fr33],[2,3257962,279846,296736,3713955,4115168,11596604,1849470,7430310,2919194,9137706,9137706,13136294,(-4735124),920870,247677]⟩,⟨[fr0,fr1,fr16,fr17,fr3,fr19,fr5,fr7,fr8,fr21,fr22,fr23,fr43,fr37,fr46,fr47],[1614,2629175334,225835722,239465952,14018536618,5877572905,1492522290,2355789558,33236184448,20305156595,(-5155491248),743142090,280673648,52626309,547522884,28281336378]⟩,⟨[fr0,fr1,fr16,fr17,fr40,fr5,fr27,fr28,fr10,fr22,fr23,fr43,fr30,fr37,fr48,fr49],[230,374665630,32182290,34124640,526446340,212689050,1577579340,525418095,1631482100,(-518574480),105900050,5192956,189710785,20693421,481179090,1370115115]⟩,⟨[fr0,fr1,fr16,fr17,fr3,fr5,fr28,fr29,fr10,fr22,fr23,fr43,fr30,fr37,fr46,fr50],[180,293216580,25186140,26706240,4782799254,166452300,411196770,2116451214,2815986840,(-492612550),82878300,24367216,148469310,4568853,37657494,2626747799]⟩,⟨[fr0,fr1,fr16,fr17,fr5,fr27,fr28,fr10,fr22,fr23,fr43,fr30,fr37,fr56,fr57,fr49],[750,1221735750,104942250,111276000,693551250,3364641615,1713319875,6178386750,(-1420334870),345326250,23628431,618622125,33716781,47438895,1021725600,3744764690]⟩,⟨[fr0,fr1,fr16,fr17,fr3,fr5,fr28,fr29,fr10,fr22,fr23,fr43,fr30,fr37,fr50,fr68],[18,29321658,2518614,2670624,202543386,16645230,41119677,44696898,227204526,(-36011396),8287830,1320944,14846931,247677,34707469,37657494]⟩,⟨[fr0,fr1,fr16,fr17,fr3,fr5,fr27,fr36,fr28,fr29,fr10,fr22,fr23,fr30,fr38,fr69],[16,26063696,2238768,2373888,27411828,14795760,138699120,33473328,36550824,57837628,116592684,(-50663655),7366960,13197272,1981416,51130652]⟩,⟨[fr0,fr1,fr16,fr17,fr5,fr7,fr36,fr8,fr21,fr22,fr23,fr43,fr38,fr70,fr71,fr54],[55740,90799400940,7799308020,8270032320,51544728900,81357936780,227243618400,663687540300,459177703260,(-45116348045),25664646900,7251606244,7223748584,650310104860,22396799920,396888307220]⟩,⟨[fr0,fr1,fr16,fr17,fr5,fr7,fr8,fr29,fr21,fr22,fr23,fr43,fr70,fr57,fr72,fr47],[412,671140172,57648276,61127616,380990820,601353964,1608065436,3297554704,1745216436,(-631016523),189699220,113170980,3863656804,1697564700,237470016,6653107800]⟩,⟨[fr0,fr1,fr16,fr17,fr45,fr2,fr5,fr28,fr10,fr22,fr23,fr43,fr30,fr38,fr70,fr48],[16,26063696,2238768,2373888,78987621,30973812,14795760,36550824,131805584,(-5644638),7366960,1155826,13197272,247677,105828896,33473328]⟩,⟨[fr0,fr1,fr16,fr17,fr5,fr7,fr8,fr29,fr21,fr22,fr23,fr43,fr70,fr71,fr57,fr73],[412,671140172,57648276,61127616,380990820,601353964,1608065436,3297554704,1745216436,1032260427,189699220,113170980,10516764604,237470016,1697564700,6653107800]⟩,⟨[fr0,fr1,fr16,fr17,fr2,fr5,fr7,fr8,fr9,fr21,fr22,fr23,fr43,fr38,fr70,fr54],[1940,3160223140,271450620,287833920,13041200720,1793985900,2831618180,32454878500,9355599200,15981427060,(-806813695),893243900,51483964,163020744,14115347060,10639192620]⟩,⟨[fr0,fr1,fr16,fr17,fr5,fr7,fr8,fr29,fr21,fr22,fr23,fr43,fr70,fr57,fr73,fr75],[412,671140172,57648276,61127616,380990820,601353964,1608065436,3297554704,1745216436,1032260427,189699220,113170980,10516764604,1697564700,6653107800,237470016]⟩,⟨[fr0,fr1,fr16,fr17,fr18,fr3,fr19,fr20,fr5,fr6,fr7,fr39,fr21,fr10,fr22,fr15],[86,140092366,12033378,12759648,24517757,939601982,128483191,16994372,79527210,4305850,125525342,16994372,196460679,981795326,(-131097966),39597410]⟩,⟨[fr0,fr1,fr16,fr17,fr18,fr3,fr5,fr6,fr77,fr28,fr29,fr10,fr42,fr78,fr79,fr24],[2,3257962,279846,296736,220587184,274071639,1849470,495354,3299318,2919194,179466307,63778364,4568853,11396060,920870,4568853]⟩,⟨[fr0,fr1,fr16,fr17,fr3,fr19,fr5,fr39,fr29,fr21,fr10,fr42,fr80,fr78,fr79,fr25],[18,29321658,2518614,2670624,109352609,27824514,16645230,2998589,63565799,33821692,137352995,10296574,128421251,40918334,8287830,1459597]⟩,⟨[fr0,fr1,fr16,fr17,fr3,fr5,fr7,fr28,fr29,fr21,fr10,fr42,fr80,fr78,fr79,fr43],[2,3257962,279846,296736,11581422,1849470,2534507,384687,8268682,4184166,13947902,2476770,9095472,3909534,920870,165118]⟩,⟨[fr89,fr16,fr17,fr18,fr2,fr58,fr26,fr6,fr77,fr28,fr81,fr90,fr91,fr92,fr93,fr88],[1,139923,148368,5418647,15151743,1761734,2686469,247677,664149,1459597,985510,1628981,5116945,5729822,7255322,460435]⟩,⟨[fr89,fr16,fr17,fr18,fr2,fr58,fr26,fr6,fr28,fr44,fr90,fr91,fr92,fr93,fr94,fr79],[6,839538,890208,50293916,73128424,12541424,18089834,1486062,8757582,9897954,9773886,32672690,16596898,45502952,2269855,2762610]⟩,⟨[fr89,fr17,fr18,fr2,fr58,fr26,fr6,fr77,fr28,fr90,fr91,fr92,fr95,fr12,fr79,fr96],[6,890208,40395962,37523426,12541424,18089834,1486062,9897954,8757582,9773886,78175642,26494852,2269855,839538,2762610,45502952]⟩,⟨[fr89,fr1,fr18,fr2,fr58,fr26,fr6,fr7,fr8,fr120,fr92,fr106,fr121,fr122,fr123,fr118],[3,4886943,20197981,18761713,4000857,6775062,743031,4378791,31796393,22751476,13247426,2269855,11302074,419769,445104,1381305]⟩]
private theorem frk9:FQ.allOk 15 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr89,fr1,fr3,fr58,fr26,fr6,fr7,fr92,fr121,fr142,fr12,fr85,fr86,fr145,fr147,fr148],[1,1628981,34159847,8947034,9871769,247677,1459597,11148469,3767358,(-1335890),139923,148368,460435,14440622,4568853,20570390]⟩,⟨[fr89,fr1,fr16,fr18,fr2,fr5,fr6,fr7,fr92,fr121,fr163,fr13,fr15,fr147,fr166,fr167],[1,1628981,139923,8286541,34017801,924735,247677,1459597,16475698,3767358,(-1129177),148368,460435,4568853,13613770,9044917]⟩,⟨[fr89,fr1,fr16,fr18,fr3,fr58,fr26,fr6,fr7,fr92,fr121,fr163,fr13,fr15,fr147,fr168],[2,3257962,279846,18389304,25411318,11764300,13613770,495354,2919194,3907634,7534716,4548531,296736,920870,9137706,22751476]⟩,⟨[fr240,fr1,fr2,fr3,fr5,fr26,fr20,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,625702,3875538,901559,1877408,300,701408,244304,2232034,300,4852337,8575290,(-4554253),44617,101233,523679]⟩,⟨[fr240,fr1,fr2,fr3,fr5,fr26,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr91,fr15],[1,625702,3875538,901559,1877408,300,244304,2232034,300,4852337,8575290,(-4554253),44617,101233,701408,523679]⟩,⟨[fr240,fr1,fr16,fr17,fr2,fr3,fr5,fr20,fr36,fr28,fr10,fr22,fr23,fr30,fr50,fr67],[4,2502808,178468,404932,34910300,3608636,7510832,2805632,19408148,9704074,34304760,(-4554853),2094716,775938,2400,977216]⟩,⟨[fr240,fr1,fr16,fr17,fr45,fr2,fr5,fr20,fr28,fr10,fr22,fr23,fr30,fr70,fr74,fr68],[8,5005616,356936,809864,42420132,73429236,15021664,5611264,19408148,65000884,(-8207547),4189432,1551876,3608636,1954432,38816296]⟩,⟨[fr240,fr1,fr16,fr17,fr45,fr2,fr5,fr20,fr7,fr8,fr21,fr22,fr23,fr70,fr73,fr67],[4,2502808,178468,404932,21210066,69215060,7510832,2805632,8928136,45592736,32500442,4021337,2094716,34304760,13092294,977216]⟩,⟨[fr240,fr1,fr16,fr17,fr45,fr2,fr5,fr20,fr28,fr10,fr22,fr23,fr30,fr70,fr76,fr68],[8,5005616,356936,809864,42420132,73429236,15021664,5611264,19408148,65000884,(-8207547),4189432,1551876,3608636,1954432,38816296]⟩,⟨[fr240,fr1,fr16,fr45,fr2,fr58,fr26,fr20,fr6,fr28,fr81,fr29,fr83,fr84,fr85,fr86],[2,1251404,89234,16190068,16712864,1703398,5458814,1402816,488608,4464068,775938,10665186,15162888,4436687,202466,1047358]⟩,⟨[fr240,fr1,fr16,fr17,fr45,fr2,fr58,fr26,fr6,fr28,fr81,fr29,fr83,fr84,fr91,fr15],[2,1251404,89234,202466,16190068,16712864,1703398,5458814,488608,4464068,775938,10665186,15162888,4436687,1402816,1047358]⟩,⟨[fr240,fr1,fr16,fr17,fr45,fr2,fr5,fr26,fr20,fr6,fr7,fr81,fr29,fr83,fr88,fr252],[6,3754212,267702,607398,12857660,90961330,3817942,7448306,4208448,1465824,13392204,29112222,67708102,36560528,3142074,10167987]⟩,⟨[fr240,fr1,fr16,fr17,fr45,fr2,fr58,fr26,fr20,fr6,fr29,fr88,fr256,fr257,fr147,fr258],[4,2502808,178468,404932,3606236,61682336,3924088,11434920,2805632,977216,19261204,2094716,30843068,932109,1551876,8928136]⟩,⟨[fr240,fr1,fr16,fr17,fr2,fr58,fr26,fr20,fr6,fr7,fr88,fr256,fr257,fr147,fr191,fr259],[4,2502808,178468,404932,42421132,3924088,11434920,2805632,977216,8928136,2094716,53710508,932109,19408148,19261204,22867440]⟩,⟨[fr240,fr1,fr16,fr17,fr2,fr5,fr20,fr6,fr7,fr82,fr87,fr88,fr256,fr147,fr226,fr261],[4,2502808,178468,404932,34910300,7510832,2805632,977216,8928136,34304760,1926621,2094716,19408148,19408148,(-3608636),34302360]⟩,⟨[fr240,fr1,fr16,fr17,fr2,fr5,fr20,fr6,fr7,fr83,fr88,fr256,fr257,fr147,fr47,fr191],[4,2502808,178468,404932,69212660,7510832,2805632,977216,8928136,2400,2094716,53710508,6648969,19408148,34304760,65000884]⟩,⟨[fr240,fr1,fr16,fr17,fr3,fr58,fr26,fr20,fr6,fr7,fr29,fr87,fr88,fr147,fr48,fr265],[2,1251404,89234,202466,81312412,17983984,21739400,1402816,488608,4464068,26855254,3389329,1047358,9704074,31443474,16622346]⟩,⟨[fr240,fr1,fr16,fr17,fr2,fr5,fr26,fr20,fr6,fr7,fr29,fr87,fr88,fr147,fr48,fr266],[2,1251404,89234,202466,58640190,2344119,1411297,1402816,488608,4464068,26855254,3389329,1047358,9704074,11115371,24033860]⟩]
private theorem frk10:FQ.allOk 15 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr0,fr1,fr16,fr17,fr2,fr19,fr5,fr7,fr8,fr9,fr51,fr21,fr10,fr22,fr23,fr37,fr52],[2,3257962,279846,296736,11940301,21053745,1849470,2919194,26867519,9512257,19814160,13246484,3229214,(-4735124),920870,247677,19814160]⟩,⟨[fr0,fr1,fr16,fr17,fr2,fr5,fr7,fr53,fr28,fr29,fr21,fr10,fr22,fr23,fr37,fr54,fr55],[4,6515924,559692,593472,797626,3698940,4169136,40078259,1669252,38049028,7468454,6458428,(-9470248),1841740,495354,39628320,40078259]⟩,⟨[fr97,fr17,fr18,fr2,fr20,fr58,fr6,fr7,fr41,fr98,fr99,fr92,fr100,fr95,fr12,fr79,fr101],[14,2077152,173326978,105335198,33319344,32371084,3467478,20434358,21321314,22805734,79344038,28068962,45317374,6850209,1958922,6446090,54640658]⟩,⟨[fr97,fr16,fr17,fr2,fr5,fr7,fr39,fr28,fr44,fr41,fr98,fr92,fr102,fr103,fr104,fr105,fr79],[2,279846,296736,45400060,1849470,2485479,495354,433715,6784214,495354,3257962,25671828,4276754,2879536,24034082,3249062,920870]⟩,⟨[fr89,fr1,fr18,fr2,fr58,fr26,fr6,fr77,fr28,fr91,fr92,fr106,fr12,fr85,fr110,fr108,fr111],[3,4886943,20197981,18761713,4000857,6775062,743031,4948977,4378791,34200878,13247426,2269855,419769,445104,11375738,1381305,11375738]⟩,⟨[fr89,fr1,fr18,fr2,fr58,fr26,fr6,fr77,fr28,fr91,fr92,fr106,fr115,fr113,fr13,fr114,fr111],[3,4886943,20197981,18761713,4000857,6775062,743031,4948977,4378791,34200878,13247426,2269855,11375738,419769,445104,1381305,11375738]⟩,⟨[fr89,fr1,fr18,fr2,fr58,fr26,fr6,fr77,fr28,fr91,fr92,fr106,fr119,fr113,fr117,fr118,fr111],[3,4886943,20197981,18761713,4000857,6775062,743031,4948977,4378791,34200878,13247426,2269855,11375738,419769,445104,1381305,11375738]⟩,⟨[fr89,fr18,fr2,fr5,fr6,fr7,fr81,fr120,fr90,fr92,fr106,fr128,fr129,fr130,fr131,fr132,fr111],[2,15956212,18446309,1849470,495354,2919194,9033416,52145,3257962,6340726,3018806,7267723,279846,296736,5396534,920870,2418322]⟩,⟨[fr97,fr1,fr17,fr3,fr20,fr58,fr26,fr6,fr7,fr41,fr99,fr92,fr139,fr140,fr95,fr12,fr79],[2,3257962,296736,71365596,11394720,17894068,19743538,495354,2919194,3045902,21346528,22296938,26700158,(-14440622),7613415,279846,920870]⟩,⟨[fr97,fr1,fr16,fr17,fr18,fr2,fr3,fr20,fr58,fr26,fr6,fr7,fr41,fr99,fr140,fr141,fr23],[10,16289810,1399230,1483680,111484690,48716258,31742026,30273442,36070024,45317374,2476770,14595970,15229510,53332324,(-45502952),11366917,4604350]⟩,⟨[fr97,fr1,fr3,fr20,fr58,fr26,fr6,fr7,fr41,fr99,fr92,fr140,fr142,fr12,fr85,fr86,fr143],[2,3257962,71365596,38094878,17894068,19743538,495354,2919194,3045902,74746844,22296938,(-41140780),7613415,279846,296736,920870,53400316]⟩,⟨[fr97,fr1,fr18,fr2,fr5,fr6,fr7,fr8,fr41,fr140,fr144,fr142,fr12,fr85,fr86,fr145,fr146],[1,1628981,11148469,17542103,924735,247677,1459597,44858241,16475698,9044917,21857192,(-1129177),139923,148368,460435,22658687,25520615]⟩,⟨[fr97,fr1,fr2,fr58,fr26,fr6,fr7,fr99,fr92,fr140,fr142,fr12,fr85,fr86,fr147,fr149,fr150],[32,52127392,819836328,13026312,42617832,7925664,46707104,68265672,356751008,(-94410564),49173855,4477536,4747776,14733920,146203296,94410564,255994412]⟩,⟨[fr97,fr1,fr18,fr2,fr3,fr58,fr26,fr6,fr77,fr99,fr140,fr142,fr12,fr85,fr86,fr151,fr152],[10,16289810,111484690,48716258,16512516,36070024,45317374,2476770,45688530,53332324,(-45502952),11366917,1399230,1483680,4604350,14595970,45502952]⟩,⟨[fr97,fr1,fr16,fr2,fr58,fr26,fr6,fr7,fr99,fr162,fr140,fr163,fr13,fr15,fr164,fr147,fr165],[4,6515924,559692,11192832,26024184,3228272,990708,5838388,11425420,13247426,(-13247426),3721141,593472,1841740,66097560,18275412,57841302]⟩,⟨[fr97,fr1,fr16,fr3,fr58,fr26,fr6,fr77,fr99,fr92,fr140,fr163,fr13,fr15,fr151,fr152,fr169],[4,6515924,559692,136639388,35788136,39487076,990708,18275412,42693056,44593876,(-28881244),1876751,593472,1841740,5838388,28881244,53400316]⟩,⟨[fr97,fr1,fr16,fr18,fr2,fr5,fr6,fr44,fr99,fr140,fr163,fr13,fr15,fr170,fr151,fr152,fr171],[8,13031848,1119384,89187752,140336824,7397880,1981416,131805584,6411960,(-18275412),13625271,1186944,3683480,95254760,11676776,18275412,90634748]⟩,⟨[fr97,fr1,fr17,fr18,fr2,fr5,fr39,fr41,fr92,fr172,fr140,fr173,fr144,fr174,fr12,fr15,fr25],[54,87964974,8011872,291538138,395985849,49935690,8995767,67643384,623436908,282067998,809450332,49651850,694066004,(-122755002),7555842,24863490,4378791]⟩,⟨[fr97,fr1,fr17,fr18,fr2,fr3,fr5,fr28,fr140,fr173,fr144,fr174,fr12,fr15,fr30,fr175,fr176],[6,9773886,890208,45554836,40156840,36699716,5548410,13706559,28766288,33888476,80136724,(-14205372),839538,2762610,4948977,21335978,743031]⟩,⟨[fr97,fr1,fr17,fr2,fr5,fr28,fr92,fr172,fr173,fr177,fr144,fr174,fr12,fr15,fr30,fr178,fr179],[6,9773886,890208,66386423,5548410,13706559,59972273,2476770,14551792,16859914,80136724,(-14205372),839538,2762610,4948977,4464633,743031]⟩,⟨[fr97,fr1,fr17,fr18,fr2,fr5,fr28,fr92,fr172,fr140,fr144,fr174,fr12,fr15,fr30,fr180,fr181],[6,9773886,890208,93734240,11791596,5548410,13706559,98854188,53702636,155985720,119765044,(-21635682),839538,2762610,4948977,12552498,1486062]⟩,⟨[fr97,fr1,fr16,fr17,fr45,fr3,fr40,fr5,fr140,fr173,fr144,fr182,fr79,fr25,fr183,fr147,fr184],[1,1628981,139923,148368,8188215,79317959,5125049,924735,1238385,22667152,6244128,3605947,460435,247677,2998589,8089261,20575069]⟩,⟨[fr97,fr1,fr16,fr17,fr3,fr5,fr92,fr140,fr177,fr144,fr182,fr79,fr25,fr183,fr147,fr198,fr199],[1,1628981,139923,148368,46034799,924735,62510497,1238385,16010520,70286208,17952309,460435,247677,2998589,8089261,18102603,57385448]⟩,⟨[fr97,fr1,fr16,fr17,fr2,fr5,fr92,fr140,fr177,fr144,fr79,fr200,fr25,fr183,fr147,fr201,fr202],[20,32579620,2798460,2967360,558643920,18494700,329513960,57859740,24342420,288436320,9208700,35607825,11571948,179103124,333863828,6618408,695643380]⟩,⟨[fr97,fr1,fr16,fr17,fr3,fr5,fr92,fr140,fr177,fr144,fr182,fr79,fr25,fr147,fr198,fr203,fr199],[144,234573264,20148912,21364992,6928869956,133161840,9301370468,58383880,2365486660,10121213952,2750054891,66302640,11676776,541147072,2906633732,23988712,9882742572]⟩,⟨[fr97,fr1,fr16,fr17,fr2,fr5,fr92,fr140,fr173,fr144,fr79,fr200,fr25,fr183,fr147,fr198,fr202],[4,6515924,559692,593472,122759464,3698940,55253400,4953540,2662348,24976512,1841740,7577777,990708,11994356,32357044,5705984,88006260]⟩,⟨[fr97,fr1,fr16,fr17,fr40,fr5,fr39,fr44,fr172,fr140,fr144,fr182,fr79,fr25,fr170,fr165,fr164],[54,87964974,7555842,8011872,159807675,49935690,8995767,729880017,276070820,859102182,817358416,122755002,24863490,4378791,526949865,908977868,1093916486]⟩,⟨[fr97,fr1,fr16,fr17,fr18,fr5,fr44,fr92,fr140,fr177,fr144,fr182,fr79,fr25,fr170,fr166,fr210],[5,8144905,699615,741840,114770896,4623675,56753245,25625245,6191925,22667152,121889248,18029735,2302175,1238385,16306940,33127567,14992945]⟩,⟨[fr97,fr1,fr16,fr17,fr18,fr2,fr5,fr39,fr44,fr140,fr144,fr79,fr200,fr170,fr166,fr220,fr202],[1,1628981,139923,148368,15469645,9864116,924735,247677,16475698,247677,4262712,460435,1317810,11906845,4073499,1459597,11769364]⟩,⟨[fr97,fr1,fr16,fr17,fr20,fr5,fr39,fr41,fr92,fr172,fr140,fr173,fr144,fr182,fr79,fr221,fr184],[84,136834404,11753532,12462912,415113444,77677740,20804868,46190452,621344728,423608203,830325581,179105863,282676422,136460604,38676540,122606148,759539739]⟩,⟨[fr97,fr1,fr16,fr17,fr3,fr5,fr39,fr92,fr140,fr177,fr144,fr182,fr79,fr221,fr198,fr147,fr199],[8,13031848,1119384,1186944,295956708,7397880,1981416,427762292,1981416,101335044,439441872,116126325,3683480,11676776,133923036,13197272,412520308]⟩,⟨[fr97,fr1,fr16,fr17,fr18,fr2,fr5,fr39,fr140,fr144,fr79,fr200,fr221,fr198,fr147,fr202,fr191],[1,1628981,139923,148368,15469645,9864116,924735,247677,247677,4262712,460435,1317810,1459597,4073499,1649659,11769364,16475698]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr97,fr1,fr16,fr17,fr5,fr39,fr44,fr92,fr172,fr140,fr144,fr182,fr79,fr221,fr170,fr152,fr165],[8,13031848,1119384,1186944,7397880,1981416,64101045,67704539,48872489,96136328,26921564,12996248,3683480,11676776,50903773,52462555,72337118]⟩,⟨[fr97,fr1,fr16,fr17,fr18,fr5,fr39,fr44,fr92,fr140,fr177,fr144,fr182,fr79,fr221,fr170,fr166],[5,8144905,699615,741840,103130077,4623675,1238385,72852250,9526240,1238385,11769364,68391016,8122655,2302175,7297985,64603955,32136859]⟩,⟨[fr97,fr1,fr16,fr17,fr45,fr3,fr20,fr5,fr28,fr92,fr173,fr144,fr182,fr79,fr30,fr176,fr184],[2,3257962,279846,296736,9784492,82351402,2476770,1849470,4568853,3315142,27996914,7534716,4735124,920870,1649659,247677,28766288]⟩,⟨[fr97,fr1,fr16,fr17,fr5,fr28,fr92,fr140,fr144,fr182,fr79,fr30,fr175,fr176,fr198,fr191,fr224],[62,100996822,8675226,9198816,57333570,141634443,309285464,1111878052,2457332300,402603224,28546970,51139429,779283802,33259425,397364188,712207812,51162876]⟩,⟨[fr97,fr1,fr16,fr17,fr18,fr2,fr5,fr28,fr140,fr144,fr182,fr79,fr30,fr175,fr198,fr191,fr225],[2,3257962,279846,296736,31434644,35084206,1849470,4568853,9044917,25624550,2258354,920870,1649659,9044917,18182623,32951396,495354]⟩,⟨[fr97,fr1,fr16,fr17,fr2,fr5,fr7,fr92,fr140,fr144,fr182,fr79,fr176,fr198,fr226,fr227,fr147],[2,3257962,279846,296736,102203164,1849470,2919194,77521392,27996914,63528544,4735124,920870,247677,55224454,(-44569996),25520144,9137706]⟩,⟨[fr97,fr1,fr16,fr17,fr2,fr5,fr28,fr172,fr140,fr177,fr144,fr182,fr79,fr30,fr178,fr179,fr191],[18,29321658,2518614,2670624,139186996,16645230,41119677,94741062,261932256,6924366,240410172,42616116,8287830,14846931,73366172,2229093,414510596]⟩,⟨[fr97,fr1,fr16,fr17,fr18,fr2,fr5,fr28,fr92,fr172,fr140,fr144,fr182,fr79,fr30,fr180,fr181],[6,9773886,839538,890208,93734240,11791596,5548410,13706559,98854188,53702636,155985720,119765044,21635682,2762610,4948977,12552498,1486062]⟩,⟨[fr97,fr1,fr16,fr17,fr18,fr2,fr5,fr39,fr28,fr41,fr92,fr172,fr140,fr173,fr144,fr79,fr232],[3,4886943,419769,445104,31441243,4727316,2774205,743031,4378791,1649659,12092719,9345524,27129944,8921179,28179866,1381305,4873593]⟩,⟨[fr97,fr16,fr17,fr18,fr2,fr3,fr20,fr58,fr26,fr6,fr7,fr41,fr172,fr173,fr233,fr234,fr86],[3,419769,445104,35724083,21429735,9480267,2267175,4000857,6775062,743031,4378791,4568853,2278676,6809565,(-2699573),(-4886943),1381305]⟩,⟨[fr97,fr16,fr17,fr18,fr2,fr3,fr20,fr58,fr26,fr6,fr7,fr41,fr140,fr235,fr236,fr86,fr237],[30,4197690,4451040,334454070,146148774,95226078,90820326,108210072,135952122,7430310,43787910,45688530,(-136508856),(-192576592),16289810,13813050,34100751]⟩,⟨[fr97,fr18,fr2,fr3,fr20,fr58,fr26,fr6,fr7,fr41,fr172,fr173,fr235,fr236,fr86,fr12,fr85],[3,35724083,21429735,9480267,2267175,4000857,6775062,743031,4378791,4568853,2278676,6809565,(-1070592),1628981,1381305,419769,445104]⟩,⟨[fr97,fr16,fr17,fr18,fr2,fr5,fr39,fr28,fr41,fr92,fr172,fr140,fr173,fr235,fr236,fr86,fr238],[3,419769,445104,31441243,4727316,2774205,743031,4378791,1649659,12092719,9345524,27129944,8921179,24921904,1628981,1381305,4873593]⟩,⟨[fr97,fr16,fr17,fr18,fr2,fr3,fr20,fr58,fr26,fr6,fr7,fr41,fr98,fr172,fr173,fr239,fr86],[3,419769,445104,35724083,21429735,9480267,2267175,4000857,6775062,743031,4378791,4568853,2187370,2278676,6809565,2699573,1381305]⟩,⟨[fr241,fr1,fr16,fr17,fr18,fr3,fr19,fr5,fr242,fr6,fr41,fr21,fr10,fr22,fr23,fr24,fr25],[1548,968586696,69067116,156708684,6856094802,29122657448,2199943158,2906691984,1085779584,186227668,1006123240,1286517158,25349421000,(-3774974591),810655092,46348620,191954924]⟩,⟨[fr241,fr1,fr16,fr17,fr3,fr40,fr26,fr242,fr27,fr6,fr28,fr29,fr22,fr23,fr24,fr30,fr31],[4,2502808,178468,404932,487919892,482626430,7510832,2805632,159826654,977216,9704074,40251018,(-71039953),2094716,13459490,775938,173286144]⟩,⟨[fr241,fr1,fr16,fr17,fr18,fr3,fr40,fr5,fr242,fr27,fr6,fr28,fr10,fr22,fr23,fr30,fr32],[40,25028080,1784680,4049320,121324925,521533724,243664,75108320,28056320,48520370,68086,97040740,634169820,(-94068900),20947160,7759380,4852037]⟩,⟨[fr241,fr1,fr16,fr17,fr5,fr242,fr27,fr7,fr36,fr28,fr29,fr21,fr10,fr22,fr23,fr24,fr33],[212,132648824,9458804,21461396,398074096,148698496,760057316,77621706,876226616,395569502,203192716,118746420,1502180648,(-534028257),111019948,16829404,25896224]⟩,⟨[fr241,fr1,fr16,fr17,fr3,fr19,fr5,fr242,fr7,fr28,fr29,fr21,fr10,fr22,fr23,fr34,fr35],[4,2502808,178468,404932,37264576,271876,7510832,2805632,1259054,7669082,269476,2034992,48963000,(-9440933),2094716,7329120,488608]⟩,⟨[fr241,fr1,fr16,fr17,fr5,fr242,fr27,fr7,fr36,fr28,fr29,fr21,fr10,fr22,fr23,fr24,fr37],[212,132648824,9458804,21461396,398074096,148698496,2030438116,177786346,209276696,295404862,1488231756,218911060,759496488,(-582889057),111019948,41259804,25896224]⟩,⟨[fr241,fr1,fr16,fr17,fr5,fr242,fr27,fr7,fr36,fr28,fr29,fr21,fr10,fr22,fr23,fr24,fr38],[212,132648824,9458804,21461396,398074096,148698496,1786134116,14102666,402276856,459088542,1131547916,55227380,1101522088,(-553572577),111019948,26601564,25896224]⟩,⟨[fr241,fr1,fr16,fr17,fr18,fr3,fr19,fr5,fr242,fr6,fr39,fr41,fr21,fr10,fr22,fr23,fr25],[1548,968586696,69067116,156708684,6856094802,29122657448,2199943158,2906691984,1085779584,139879048,46348620,1006123240,1286517158,25349421000,(-3774974591),810655092,191954924]⟩,⟨[fr241,fr1,fr16,fr17,fr18,fr3,fr40,fr19,fr5,fr242,fr41,fr10,fr42,fr22,fr23,fr43,fr25],[108,67575816,4818636,10933164,624261988,2870247560,523578168,106372,202792464,75752064,130032652,1985830304,1891508,(-300211831),56557332,4330876,13392204]⟩,⟨[fr241,fr1,fr16,fr17,fr2,fr5,fr242,fr27,fr7,fr8,fr44,fr29,fr21,fr22,fr23,fr43,fr31],[12,7508424,535404,1214796,97212572,22532496,8416896,146889000,26784408,9440728,9849244,127337480,28907964,(-63823529),6284148,977216,161547240]⟩,⟨[fr241,fr1,fr16,fr17,fr45,fr2,fr3,fr5,fr242,fr27,fr7,fr8,fr21,fr10,fr22,fr23,fr33],[4,2502808,178468,404932,7326720,9502684,22880612,7510832,2805632,14658240,8928136,19408148,19408148,24532600,(-9440933),2094716,488608]⟩,⟨[fr241,fr1,fr16,fr17,fr3,fr19,fr5,fr242,fr36,fr28,fr29,fr10,fr22,fr23,fr30,fr34,fr35],[4,2502808,178468,404932,33194592,271876,7510832,2805632,2034992,9704074,269476,48963000,(-9440933),2094716,775938,7329120,488608]⟩,⟨[fr241,fr1,fr16,fr17,fr19,fr5,fr242,fr36,fr28,fr22,fr23,fr43,fr30,fr37,fr46,fr191,fr47],[3228,2019766056,144023676,326780124,11595459350,6061241424,2264145024,40056664606,7831187718,(-10251197071),1690435812,553720480,626181966,103822590,1080193308,52455713388,54677814720]⟩,⟨[fr241,fr1,fr16,fr17,fr40,fr5,fr242,fr27,fr28,fr22,fr23,fr30,fr37,fr46,fr191,fr48,fr49],[80,50056160,3569360,8098640,253942494,150216640,56112640,1074258160,194081480,(-225379330),41894320,15518760,13428227,7312134,1046075186,119598420,1007069025]⟩,⟨[fr241,fr1,fr16,fr17,fr3,fr5,fr242,fr28,fr29,fr10,fr22,fr23,fr43,fr30,fr37,fr46,fr50],[540,337879080,24093180,54665820,14959229658,1013962320,378760320,1310049990,6902886078,8415731460,(-1536792185),282786660,77632592,104751630,14556111,130085838,8528642473]⟩,⟨[fr241,fr1,fr16,fr17,fr5,fr242,fr27,fr28,fr10,fr22,fr23,fr43,fr30,fr37,fr56,fr57,fr49],[21000,13139742000,936957000,2125893000,39431868000,14729568000,90368816730,50946388500,170627320500,(-39677246740),10997259000,709274512,4073674500,867152337,1268255790,31635747450,103470712255]⟩,⟨[fr241,fr1,fr16,fr17,fr3,fr5,fr242,fr28,fr29,fr10,fr22,fr23,fr43,fr30,fr37,fr50,fr68],[108,67575816,4818636,10933164,1086811104,202792464,75752064,262009998,227149452,1307342760,(-215816551),56557332,7817728,20950326,1465824,130726256,260171676]⟩,⟨[fr241,fr1,fr16,fr17,fr3,fr5,fr242,fr27,fr36,fr28,fr29,fr10,fr22,fr23,fr30,fr38,fr69],[8,5005616,356936,809864,9383636,15021664,5611264,68405120,19271976,19408148,27140516,56122444,(-25532257),4189432,1551876,977216,26601564]⟩]
private theorem frk12:FQ.allOk 16 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr241,fr1,fr16,fr17,fr5,fr242,fr7,fr36,fr8,fr21,fr22,fr23,fr43,fr38,fr70,fr71,fr54],[11148,6975325896,497390316,1128545484,20932688784,7819296384,24882715032,44904322782,127066955232,90578731854,(-9569141521),5837973492,1442236676,1399389556,126165984440,4401988148,76323718780]⟩,⟨[fr241,fr1,fr16,fr17,fr45,fr5,fr242,fr28,fr29,fr10,fr22,fr23,fr43,fr30,fr38,fr70,fr72],[480,300336960,21416160,48591840,1291799883,901299840,336675840,1164488880,1681969784,3059068148,(-233686227),251365920,67928518,93112560,14556111,4550969692,115631856]⟩,⟨[fr241,fr1,fr16,fr17,fr5,fr242,fr7,fr8,fr29,fr21,fr22,fr23,fr43,fr70,fr71,fr57,fr73],[412,257789224,18382204,41707996,773615696,288980096,919598008,1443130132,3252921676,1721084688,972373671,215755748,111635192,10231501800,234252328,1674527880,6420156964]⟩,⟨[fr241,fr1,fr16,fr17,fr2,fr5,fr242,fr7,fr8,fr9,fr21,fr22,fr23,fr43,fr38,fr70,fr54],[388,242772376,17311396,39278404,2554812986,728550704,272146304,866029192,6269670554,1847175162,3152542874,(-182998871),203187452,10709456,31330792,2716897400,2032513600]⟩,⟨[fr241,fr1,fr16,fr17,fr5,fr242,fr7,fr8,fr29,fr21,fr22,fr23,fr43,fr70,fr57,fr73,fr75],[412,257789224,18382204,41707996,773615696,288980096,919598008,1443130132,3252921676,1721084688,972373671,215755748,111635192,10231501800,1674527880,6420156964,234252328]⟩,⟨[fr241,fr1,fr16,fr17,fr3,fr19,fr20,fr5,fr6,fr7,fr39,fr21,fr10,fr42,fr22,fr99,fr15],[172,107620744,7674124,17412076,1754245076,314295900,16579341,322965776,7109988,383909848,34910300,417275182,1857366362,18330959,(-265679279),120642176,90072788]⟩,⟨[fr241,fr1,fr16,fr17,fr18,fr3,fr5,fr242,fr6,fr77,fr28,fr29,fr10,fr42,fr78,fr79,fr24],[4,2502808,178468,404932,469703948,580054998,7510832,2805632,977216,1551876,8928136,382364882,131345500,9704074,23963001,2094716,9704074]⟩,⟨[fr241,fr1,fr16,fr17,fr3,fr19,fr5,fr242,fr39,fr29,fr21,fr10,fr42,fr80,fr78,fr79,fr25],[36,22525272,1606212,3644388,188599708,56354574,67597488,25250688,4330876,139879048,65016326,251847982,26651216,323407018,94296109,18852444,4464068]⟩,⟨[fr241,fr1,fr16,fr17,fr3,fr19,fr5,fr242,fr28,fr29,fr21,fr10,fr42,fr80,fr78,fr79,fr43],[12,7508424,535404,1214796,72705088,26580150,22532496,8416896,26784408,44783148,2327814,109134482,14658240,23096278,23436719,6284148,977216]⟩,⟨[fr241,fr1,fr16,fr17,fr45,fr2,fr58,fr26,fr242,fr6,fr7,fr29,fr87,fr88,fr147,fr267,fr34],[4,2502808,178468,404932,34449304,61682336,3924088,11434920,2805632,977216,8928136,19261204,14489425,2094716,19408148,61686136,30843068]⟩,⟨[fr241,fr1,fr16,fr17,fr45,fr2,fr58,fr26,fr242,fr7,fr29,fr87,fr88,fr147,fr267,fr34,fr33],[12,7508424,535404,1214796,115563112,89279840,16658344,39190840,8416896,26784408,38239292,44689795,6284148,58224444,238805288,97415284,1465824]⟩,⟨[fr241,fr1,fr16,fr17,fr45,fr2,fr58,fr26,fr242,fr7,fr29,fr87,fr88,fr147,fr267,fr34,fr37],[12,7508424,535404,1214796,135107432,55077280,21544424,44076920,8416896,26784408,18694972,53240435,6284148,58224444,263235688,72984884,1465824]⟩,⟨[fr241,fr1,fr16,fr17,fr45,fr2,fr3,fr58,fr26,fr242,fr7,fr87,fr88,fr147,fr267,fr34,fr38],[4,2502808,178468,404932,51267468,7241356,283116,8810168,16321000,2805632,8928136,18153985,2094716,19408148,86116536,25956988,488608]⟩,⟨[fr241,fr1,fr16,fr17,fr45,fr2,fr5,fr242,fr6,fr81,fr87,fr88,fr256,fr170,fr152,fr191,fr25],[36,22525272,1606212,3644388,375682260,46348620,67597488,25250688,4330876,576586920,39659929,18852444,85391972,446554268,22320340,585007956,4464068]⟩,⟨[fr269,fr16,fr17,fr45,fr2,fr270,fr58,fr26,fr242,fr6,fr7,fr8,fr44,fr90,fr91,fr88,fr96],[1,44617,101233,13427577,3826625,2796327,48913,1926621,701408,244304,2232034,3691700,8543737,625702,10558828,523679,6778658]⟩,⟨[fr269,fr16,fr17,fr45,fr2,fr58,fr26,fr242,fr6,fr7,fr28,fr44,fr90,fr91,fr94,fr79,fr96],[4,178468,404932,53710308,11578064,3924088,11434920,2805632,977216,8854664,73472,19261204,2502808,49692184,1162607,2094716,30843068]⟩,⟨[fr269,fr17,fr45,fr2,fr58,fr26,fr242,fr6,fr7,fr28,fr44,fr90,fr91,fr95,fr12,fr79,fr96],[4,404932,53710308,11578064,3924088,11434920,2805632,977216,8854664,73472,19261204,2502808,49692184,1162607,178468,2094716,30843068]⟩,⟨[fr269,fr1,fr2,fr5,fr242,fr6,fr36,fr28,fr120,fr9,fr285,fr121,fr122,fr123,fr118,fr191,fr47],[1,625702,16916446,1877708,701408,244304,13040908,2232034,650,386669,(-4554853),3624190,44617,101233,523679,16250221,8576190]⟩,⟨[fr269,fr1,fr45,fr2,fr5,fr242,fr6,fr7,fr285,fr121,fr122,fr123,fr118,fr191,fr48,fr147,fr266],[1,625702,13427577,17303765,1877708,701408,244304,2232034,8873374,3624190,44617,101233,523679,16250221,4852037,4852037,13428227]⟩,⟨[fr269,fr1,fr45,fr58,fr26,fr242,fr6,fr7,fr36,fr106,fr121,fr122,fr123,fr118,fr191,fr147,fr287],[2,1251404,11433620,799437,4554853,1402816,488608,4464068,15421534,1162607,7248380,89234,202466,1047358,9630602,9704074,21210566]⟩,⟨[fr269,fr1,fr45,fr2,fr5,fr242,fr6,fr81,fr120,fr285,fr121,fr122,fr123,fr118,fr191,fr170,fr151],[1,625702,13427577,3875538,1877708,701408,244304,8576190,4852037,4021337,3624190,44617,101233,523679,16250221,13428227,2232034]⟩,⟨[fr269,fr1,fr45,fr2,fr58,fr26,fr242,fr6,fr7,fr106,fr121,fr122,fr123,fr118,fr226,fr147,fr289],[2,1251404,11433620,21210566,799437,4554853,1402816,488608,4464068,1162607,7248380,89234,202466,1047358,9630602,9704074,15421534]⟩,⟨[fr269,fr1,fr17,fr45,fr3,fr58,fr26,fr242,fr6,fr7,fr139,fr121,fr95,fr12,fr79,fr147,fr292],[12,7508424,1214796,161130924,111900916,54193396,76725892,8416896,2931648,26784408,127263396,43490280,24698387,535404,6284148,58224444,134950336]⟩,⟨[fr269,fr2,fr3,fr5,fr242,fr6,fr7,fr173,fr335,fr336,fr86,fr333,fr12,fr85,fr334,fr147,fr337],[12,104730900,216654468,22532496,8416896,2931648,26784408,102914280,38484664,2502808,6284148,(-13664559),535404,1214796,161130924,58224444,205820760]⟩,⟨[fr269,fr45,fr2,fr5,fr242,fr6,fr7,fr335,fr336,fr86,fr333,fr12,fr85,fr334,fr191,fr147,fr347],[12,102906480,207645180,22532496,8416896,2931648,26784408,38484664,2502808,6284148,12064011,535404,1214796,58224444,195002652,58224444,102914280]⟩,⟨[fr269,fr45,fr58,fr26,fr242,fr6,fr7,fr335,fr336,fr86,fr333,fr12,fr85,fr334,fr191,fr147,fr287],[12,68601720,11772264,34304760,8416896,2931648,26784408,38484664,2502808,6284148,3487821,535404,1214796,92529204,57783612,58224444,127263396]⟩]
private theorem frk13:FQ.allOk 16 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr97,fr1,fr18,fr2,fr3,fr20,fr58,fr26,fr6,fr7,fr41,fr99,fr106,fr12,fr85,fr107,fr108,fr109],[5,8144905,55742345,24358129,15871013,15136721,6668095,11291770,1238385,7297985,7614755,26666162,11366917,699615,741840,5687869,2302175,5687869]⟩,⟨[fr97,fr1,fr18,fr2,fr3,fr20,fr58,fr26,fr6,fr7,fr41,fr99,fr106,fr112,fr113,fr13,fr114,fr109],[5,8144905,55742345,24358129,15871013,15136721,6668095,11291770,1238385,7297985,7614755,26666162,11366917,5687869,699615,741840,2302175,5687869]⟩,⟨[fr97,fr1,fr18,fr2,fr3,fr20,fr58,fr26,fr6,fr7,fr41,fr99,fr106,fr116,fr113,fr117,fr118,fr109],[5,8144905,55742345,24358129,15871013,15136721,6668095,11291770,1238385,7297985,7614755,26666162,11366917,5687869,699615,741840,2302175,5687869]⟩,⟨[fr97,fr18,fr2,fr3,fr20,fr58,fr26,fr6,fr7,fr41,fr98,fr106,fr85,fr124,fr125,fr126,fr127,fr109],[5,55742345,24358129,15871013,15136721,6668095,11291770,1238385,7297985,7614755,8144905,11366917,357936,699615,383904,34811067,2302175,5687869]⟩,⟨[fr247,fr1,fr16,fr17,fr2,fr19,fr5,fr248,fr7,fr8,fr9,fr51,fr21,fr10,fr22,fr23,fr37,fr52],[4,2502808,178468,404932,24938218,41534080,7510832,2805632,8928136,54383202,18767026,39088640,27512162,4988280,(-9440933),2094716,488608,39088640]⟩,⟨[fr247,fr1,fr16,fr17,fr2,fr5,fr248,fr7,fr53,fr28,fr29,fr21,fr10,fr22,fr23,fr37,fr54,fr55],[4,2502808,178468,404932,2171164,7510832,2805632,7969198,39534066,958938,37534052,8745136,4988280,(-9440933),2094716,488608,39088640,39534066]⟩,⟨[fr247,fr1,fr16,fr17,fr45,fr2,fr5,fr248,fr6,fr7,fr51,fr88,fr257,fr147,fr31,fr52,fr191,fr260],[4,2502808,178468,404932,53710508,69215060,7510832,2805632,977216,8928136,34304760,2094716,15225759,19408148,34304760,34304760,65000884,88017668]⟩,⟨[fr271,fr16,fr17,fr45,fr2,fr3,fr20,fr58,fr26,fr248,fr6,fr7,fr41,fr98,fr99,fr272,fr88,fr101],[60,2677020,6073980,805654620,358729368,178239496,180546872,151390524,264053004,42084480,14658240,133922040,97040740,37542120,375265944,32282967,31420740,277587612]⟩,⟨[fr271,fr16,fr17,fr45,fr2,fr3,fr20,fr58,fr26,fr248,fr6,fr7,fr41,fr98,fr99,fr94,fr79,fr101],[60,2677020,6073980,805654620,358729368,178239496,180546872,151390524,264053004,42084480,14658240,133922040,97040740,37542120,375265944,63703707,31420740,277587612]⟩,⟨[fr271,fr17,fr45,fr3,fr20,fr58,fr248,fr6,fr28,fr41,fr98,fr100,fr103,fr95,fr12,fr79,fr101,fr273],[8,809864,15866332,24484600,10959368,23341282,5611264,1954432,17856272,1034584,5005616,38362946,53191338,(-8140311),356936,4189432,11993952,72848312]⟩,⟨[fr271,fr17,fr45,fr2,fr20,fr5,fr248,fr6,fr28,fr41,fr98,fr103,fr95,fr12,fr79,fr101,fr191,fr274],[4,404932,46296112,69215060,5479684,7510832,2805632,977216,8928136,517292,2502808,7414196,5520581,178468,2094716,5996976,64483592,40301736]⟩,⟨[fr271,fr17,fr45,fr2,fr58,fr26,fr248,fr6,fr7,fr98,fr95,fr12,fr79,fr101,fr226,fr227,fr147,fr281],[4,404932,53710308,36424156,5923080,13433912,2805632,977216,8928136,2502808,2162103,178468,2094716,5996976,11265236,(-5996976),19408148,20848108]⟩,⟨[fr271,fr16,fr17,fr45,fr2,fr40,fr5,fr248,fr7,fr39,fr44,fr41,fr98,fr102,fr103,fr104,fr105,fr79],[4,178468,404932,49227760,86468532,47547168,7510832,2805632,8928136,977216,16476500,977216,2502808,11993952,3505332,46031352,6509285,2094716]⟩,⟨[fr284,fr1,fr45,fr2,fr58,fr26,fr248,fr6,fr7,fr28,fr44,fr91,fr106,fr12,fr85,fr110,fr108,fr111],[2,1251404,26855154,5789032,799437,4554853,1402816,488608,4427332,36736,9630602,23594688,1162607,89234,202466,7710767,1047358,7710767]⟩,⟨[fr284,fr1,fr45,fr2,fr58,fr26,fr248,fr6,fr7,fr28,fr44,fr91,fr106,fr115,fr113,fr13,fr114,fr111],[2,1251404,26855154,5789032,799437,4554853,1402816,488608,4427332,36736,9630602,23594688,1162607,7710767,89234,202466,1047358,7710767]⟩,⟨[fr284,fr1,fr45,fr2,fr58,fr26,fr248,fr6,fr7,fr28,fr44,fr91,fr106,fr119,fr113,fr117,fr118,fr111],[2,1251404,26855154,5789032,799437,4554853,1402816,488608,4427332,36736,9630602,23594688,1162607,7710767,89234,202466,1047358,7710767]⟩,⟨[fr284,fr45,fr2,fr58,fr26,fr248,fr6,fr7,fr28,fr9,fr90,fr106,fr128,fr129,fr130,fr131,fr132,fr111],[4,42043506,21208666,1598874,9109706,2805632,977216,5057463,3870673,11666802,2502808,2325214,9630602,178468,404932,7097376,2094716,4772832]⟩,⟨[fr271,fr1,fr16,fr17,fr45,fr2,fr3,fr58,fr248,fr6,fr7,fr28,fr41,fr99,fr162,fr140,fr141,fr23],[20,12514040,892340,2024660,180533872,31558788,31577788,138481176,14028160,4886080,2887614,41753066,4511536,112574608,88017668,(-92529204),21234569,10473580]⟩,⟨[fr271,fr1,fr45,fr3,fr58,fr26,fr248,fr6,fr7,fr8,fr41,fr99,fr140,fr142,fr12,fr85,fr86,fr294],[12,7508424,280707380,239164312,54193396,76725892,8416896,2931648,26784408,323565744,127263396,211036512,(-127263396),24698387,535404,1214796,6284148,119576456]⟩,⟨[fr271,fr1,fr45,fr2,fr58,fr26,fr248,fr6,fr7,fr8,fr41,fr99,fr140,fr142,fr12,fr85,fr86,fr295],[28,17519656,256376700,239164312,46729820,99305644,19639424,6840512,62496952,37493800,57783612,14089904,(-57783612),17768851,1249276,2834524,14663012,119595456]⟩,⟨[fr271,fr1,fr16,fr45,fr3,fr58,fr248,fr6,fr7,fr28,fr41,fr99,fr162,fr140,fr163,fr13,fr15,fr160],[8,5005616,356936,69057670,31566388,61704228,5611264,1954432,10622682,7233590,8116372,63965116,38362946,(-46479318),10071767,809864,4189432,15779394]⟩,⟨[fr271,fr1,fr16,fr45,fr2,fr58,fr26,fr248,fr6,fr7,fr99,fr162,fr140,fr163,fr13,fr15,fr164,fr147],[8,5005616,356936,78528810,27058652,46370584,3608636,5611264,1954432,17856272,28790092,28891806,(-28891806),7140515,809864,4189432,13533126,38816296]⟩,⟨[fr271,fr1,fr16,fr45,fr2,fr3,fr58,fr26,fr248,fr6,fr77,fr99,fr140,fr163,fr13,fr15,fr151,fr152],[20,12514040,892340,268551540,119576456,27066252,50463508,88017668,14028160,4886080,97040740,112574608,(-92529204),21234569,2024660,10473580,44640680,92529204]⟩,⟨[fr271,fr1,fr17,fr45,fr5,fr248,fr6,fr7,fr39,fr28,fr41,fr172,fr140,fr173,fr144,fr174,fr12,fr15],[132,82592664,13362756,1436977652,247857456,92585856,5508852,17879508,26739276,276748980,28990308,308723236,923918676,529009716,1091337488,(-203788701),5889444,69125628]⟩,⟨[fr271,fr1,fr16,fr17,fr45,fr40,fr5,fr248,fr39,fr44,fr41,fr172,fr140,fr173,fr144,fr182,fr79,fr25],[324,202727448,14455908,32799492,2525331928,1162786616,608377392,227256192,38977884,739085484,143736128,1585342076,4852151044,804865844,4537171344,848664981,169671996,40176612]⟩,⟨[fr271,fr1,fr16,fr17,fr3,fr40,fr5,fr248,fr28,fr140,fr144,fr182,fr79,fr30,fr175,fr296,fr176,fr297],[20,12514040,892340,2024660,1767183816,1791281116,37554160,14028160,48520370,999775100,2072034000,388379545,10473580,3879690,333262700,300907120,36560528,68234976]⟩,⟨[fr271,fr1,fr16,fr17,fr20,fr248,fr28,fr172,fr140,fr144,fr182,fr79,fr30,fr296,fr176,fr298,fr191,fr223],[1076,673255352,48007892,108926708,5027352956,754715008,2610395906,1233616012,6167380660,11299925712,2111912617,563478604,208727322,6607228420,88665716,85539672,10878009376,2020413808]⟩,⟨[fr271,fr1,fr16,fr17,fr45,fr20,fr5,fr248,fr28,fr172,fr140,fr144,fr182,fr79,fr30,fr298,fr191,fr299],[12,7508424,535404,1214796,117122090,29112222,98151174,8416896,29112222,44008834,102914280,73283504,13664559,6284148,2327814,2931648,195002652,75618678]⟩,⟨[fr271,fr1,fr16,fr17,fr45,fr2,fr5,fr248,fr7,fr140,fr173,fr144,fr182,fr79,fr176,fr226,fr227,fr147],[4,2502808,178468,404932,53710308,12839528,7510832,2805632,8928136,17995084,35853996,50486928,9440933,2094716,488608,(-78415100),13109004,19408148]⟩,⟨[fr271,fr1,fr16,fr17,fr45,fr5,fr248,fr28,fr140,fr144,fr79,fr200,fr30,fr179,fr191,fr202,fr304,fr305],[8,5005616,356936,809864,2876023016,15021664,5611264,19408148,672742452,1374478424,4189432,185932361,1551876,69215060,1514302968,3548770668,136475688,1364893052]⟩,⟨[fr271,fr1,fr16,fr17,fr45,fr5,fr248,fr28,fr140,fr177,fr144,fr182,fr79,fr30,fr179,fr191,fr202,fr306],[20,12514040,892340,2024660,229797452,37554160,14028160,48520370,(-58208892),68237844,229017392,38423197,10473580,3879690,2443040,373865220,35125872,33778492]⟩,⟨[fr271,fr1,fr16,fr17,fr45,fr2,fr5,fr248,fr28,fr140,fr144,fr182,fr79,fr30,fr179,fr191,fr54,fr164],[4,2502808,178468,404932,73254628,68237844,7510832,2805632,9704074,63621240,141739240,9440933,2094716,775938,488608,74773044,68507320,136878468]⟩]
private theorem frk14:FQ.allOk 17 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr271,fr1,fr16,fr17,fr45,fr2,fr5,fr248,fr28,fr172,fr144,fr79,fr200,fr30,fr191,fr202,fr322,fr57],[12,7508424,535404,1214796,151426850,178532958,22532496,8416896,29112222,9704074,4673984,6284148,12064011,2327814,195002652,102914280,2931648,29112222]⟩,⟨[fr271,fr1,fr16,fr17,fr45,fr5,fr248,fr28,fr92,fr172,fr140,fr144,fr182,fr79,fr30,fr180,fr323,fr181],[12,7508424,535404,1214796,77152908,22532496,8416896,29112222,188631860,107323616,307721124,229638064,42981039,6284148,2327814,28907964,6370792,2931648]⟩,⟨[fr271,fr1,fr16,fr17,fr40,fr5,fr248,fr28,fr92,fr172,fr140,fr144,fr182,fr79,fr30,fr180,fr323,fr181],[12,7508424,535404,1214796,77152908,22532496,8416896,29112222,111478952,107323616,307721124,229638064,42981039,6284148,2327814,28907964,6370792,2931648]⟩,⟨[fr271,fr1,fr16,fr17,fr45,fr40,fr5,fr248,fr7,fr39,fr28,fr41,fr172,fr140,fr173,fr144,fr79,fr232],[12,7508424,535404,1214796,125125480,23871692,22532496,8416896,5882250,2931648,20902158,5473376,33073796,96679660,41414396,104554416,6284148,19527855]⟩,⟨[fr271,fr16,fr17,fr45,fr2,fr3,fr58,fr248,fr6,fr7,fr28,fr41,fr162,fr140,fr233,fr234,fr86,fr324],[20,892340,2024660,180533872,31558788,31577788,138481176,14028160,4886080,2887614,41753066,4511536,88017668,(-92529204),(-125088648),(-12514040),10473580,21234569]⟩,⟨[fr271,fr17,fr45,fr2,fr3,fr58,fr248,fr6,fr7,fr28,fr41,fr162,fr140,fr233,fr234,fr86,fr325,fr12],[20,2024660,180533872,31558788,31577788,138481176,14028160,4886080,2887614,41753066,4511536,88017668,(-92529204),(-125088648),(-12514040),10473580,21234569,892340]⟩,⟨[fr271,fr16,fr17,fr45,fr2,fr20,fr5,fr248,fr6,fr41,fr172,fr140,fr233,fr234,fr86,fr191,fr326,fr25],[108,4818636,10933164,763934390,10957902,65016326,202792464,75752064,12992628,130032652,619282906,1729760760,1306226600,(-67575816),56557332,1624991216,256903071,13392204]⟩,⟨[fr271,fr16,fr17,fr45,fr3,fr40,fr5,fr248,fr28,fr140,fr173,fr233,fr234,fr86,fr326,fr30,fr296,fr176],[4,178468,404932,27492300,39357564,269476,7510832,2805632,9704074,17995084,22744992,47984120,(-2502808),2094716,9440933,775938,13109004,488608]⟩,⟨[fr271,fr16,fr17,fr45,fr5,fr248,fr6,fr28,fr172,fr140,fr233,fr234,fr86,fr191,fr326,fr30,fr178,fr179],[120,5354040,12147960,1511959978,225324960,84168960,204258,291122220,682690190,1902509460,1434076720,(-75084240),62841480,2241514236,282206700,23278140,365496,14556111]⟩,⟨[fr271,fr16,fr17,fr40,fr5,fr248,fr28,fr92,fr172,fr140,fr233,fr234,fr86,fr191,fr326,fr30,fr180,fr181],[12,535404,1214796,83523700,22532496,8416896,29112222,92366576,107323616,307721124,222129640,(-7508424),6284148,19112376,42981039,2327814,28907964,2931648]⟩,⟨[fr271,fr16,fr17,fr45,fr2,fr58,fr26,fr248,fr6,fr7,fr140,fr233,fr234,fr86,fr226,fr227,fr147,fr324],[20,892340,2024660,268551540,119576456,50463508,88017668,14028160,4886080,44640680,(-92529204),(-125088648),(-12514040),10473580,(-27066252),(-92529204),97040740,21234569]⟩,⟨[fr271,fr17,fr45,fr2,fr58,fr26,fr248,fr6,fr7,fr140,fr233,fr234,fr86,fr226,fr227,fr147,fr325,fr12],[20,2024660,268551540,119576456,50463508,88017668,14028160,4886080,44640680,(-92529204),(-125088648),(-12514040),10473580,(-27066252),(-92529204),97040740,21234569,892340]⟩,⟨[fr271,fr16,fr17,fr45,fr2,fr5,fr248,fr7,fr39,fr140,fr173,fr233,fr234,fr86,fr226,fr227,fr147,fr326],[4,178468,404932,52733092,3067368,7510832,2805632,8928136,977216,10177356,35853996,32348664,(-2502808),2094716,(-78415100),9200140,19408148,6509285]⟩,⟨[fr271,fr16,fr17,fr45,fr2,fr3,fr58,fr248,fr6,fr7,fr28,fr41,fr162,fr140,fr235,fr236,fr86,fr237],[60,2677020,6073980,541601616,94676364,94733364,415443528,42084480,14658240,8662842,125259198,13534608,264053004,(-277587612),(-362751904),12514040,31420740,63703707]⟩,⟨[fr271,fr45,fr2,fr3,fr58,fr26,fr248,fr6,fr77,fr140,fr235,fr236,fr86,fr333,fr12,fr85,fr151,fr152],[60,805654620,358729368,81198756,151390524,264053004,42084480,14658240,291122220,(-277587612),(-362751904),12514040,31420740,63703707,2677020,6073980,133922040,277587612]⟩,⟨[fr271,fr2,fr5,fr248,fr7,fr39,fr92,fr140,fr235,fr236,fr86,fr333,fr12,fr85,fr226,fr227,fr147,fr359],[12,281250780,22532496,8416896,26784408,2931648,164486688,138094056,314672776,2502808,6284148,(-19527855),535404,1214796,30515964,135162408,58224444,322685964]⟩,⟨[fr271,fr16,fr17,fr45,fr5,fr248,fr6,fr7,fr39,fr28,fr41,fr172,fr140,fr173,fr235,fr236,fr86,fr238],[132,5889444,13362756,1436977652,247857456,92585856,5508852,17879508,26739276,276748980,28990308,308723236,923918676,529009716,1036275712,27530888,69125628,203788701]⟩,⟨[fr271,fr16,fr17,fr45,fr2,fr58,fr248,fr6,fr7,fr28,fr41,fr98,fr172,fr162,fr140,fr173,fr239,fr86],[42,1873914,4251786,429104588,235170498,112440090,29459136,10260768,20273994,73471434,18947562,1420496,39201733,95651913,3005724,70238517,24858988,21994518]⟩]
private theorem frk15:FQ.allOk 17 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr282,fr1,fr45,fr2,fr3,fr20,fr58,fr26,fr283,fr6,fr7,fr41,fr99,fr106,fr12,fr85,fr107,fr108,fr109],[60,37542120,805654620,358729368,178239496,180546872,23983110,136645590,42084480,14658240,133922040,97040740,337723824,127407414,2677020,6073980,69396903,31420740,69396903]⟩,⟨[fr282,fr1,fr45,fr2,fr3,fr20,fr58,fr26,fr283,fr6,fr7,fr41,fr99,fr106,fr112,fr113,fr13,fr114,fr109],[60,37542120,805654620,358729368,178239496,180546872,23983110,136645590,42084480,14658240,133922040,97040740,337723824,127407414,69396903,2677020,6073980,31420740,69396903]⟩,⟨[fr282,fr1,fr45,fr2,fr3,fr20,fr58,fr26,fr283,fr6,fr7,fr41,fr99,fr106,fr116,fr113,fr117,fr118,fr109],[60,37542120,805654620,358729368,178239496,180546872,23983110,136645590,42084480,14658240,133922040,97040740,337723824,127407414,69396903,2677020,6073980,31420740,69396903]⟩,⟨[fr282,fr45,fr2,fr3,fr20,fr58,fr26,fr283,fr6,fr7,fr41,fr98,fr106,fr85,fr124,fr125,fr126,fr127,fr109],[60,805654620,358729368,178239496,180546872,23983110,136645590,42084480,14658240,133922040,97040740,37542120,127407414,2195577,2677020,3878403,375265944,31420740,69396903]⟩,⟨[fr329,fr2,fr5,fr26,fr283,fr6,fr51,fr330,fr331,fr332,fr86,fr333,fr12,fr85,fr334,fr191,fr147,fr52,fr151],[12,166476348,1948080,20584416,8416896,2931648,41161032,41161032,120806728,2502808,6284148,(-3372351),535404,1214796,161130924,112664988,58224444,41161032,26784408]⟩,⟨[fr329,fr45,fr2,fr5,fr283,fr6,fr7,fr51,fr330,fr331,fr332,fr86,fr333,fr12,fr85,fr191,fr147,fr52,fr338],[12,161130924,207645180,22532496,8416896,2931648,26784408,102914280,102914280,244313224,2502808,6284148,(-13664559),535404,1214796,195002652,58224444,102914280,264053004]⟩,⟨[fr329,fr45,fr2,fr5,fr283,fr6,fr7,fr355,fr330,fr331,fr332,fr86,fr333,fr12,fr85,fr191,fr147,fr55,fr347],[24,322261848,415290360,45064992,16833792,5863296,53568816,58224444,(-58224444),(-39479560),5005616,12568296,38684133,1070808,2429592,390005304,116448888,58224444,264053004]⟩]
private theorem frk16:FQ.allOk 18 frc16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointP32_0_63:Rules53 .p 32 ⟨18466838,17542103,-16475698,4516708,9097062,-13613170,-4528209,0,1628981,24761639,247677,1459597,-3767358,0,139923,148368,460435⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.pay.pos h.pay.pole.1 un ue erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 1 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.pay.pos h.pay.pole.1 un ue erz z0x0 z0x1 z0x2 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.pos ezr erz z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.so h.limit h.pay.pos ut ez z0x0 z0x1 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.limit h.pay.pos ut erz z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 5 ζ h.q.hc h.q.hL h.q.hX h.bi h.limit re ut ez ezr erz z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d0x0 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.pos h.pay.floor ezr erz z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi av ezr erz az z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.limit h.pay.pos ut erz z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (62) with d2x0|d2x0
     ·rcases step53 w (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.pay.pole.1 un ezr z0x0 z0x1 d0x0 d1x3 d2x0 d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d4x0
     ·rcases step53 a (2) with d3x0|d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.pay.pole.1 un ue ay ezr erz z0x0 z0x1 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 h.oddLimit ut ez ezr erz z0x0 z0x1 d1x3 d3x0 d4x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 15 ζ h.q.hc h.q.hL h.q.hX h.bi h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 r (1) with d5x0|d5x0
        ·rcases step53 p (88) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.hv.1 ez erz z0x0 d0x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi re ut erz z0x0 z0x1 d1x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d4x0 d5x0
    ·rcases step53 k (8) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 17 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.limit re ut ez erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·rcases step53 p (87) with d3x0|d3x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 18 ζ h.q.hc h.q.hL h.q.hX h.bi h.pay.pole.1 re un ezr z0x0 z0x1 d0x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 p (86) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 19 ζ h.q.hc h.q.hL h.q.hX h.bi h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d6x0
        ·rcases step53 r (1) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 21 ζ h.q.hc h.q.hL h.q.hX h.bi h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d2x0 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi ut erz z0x0 z0x1 d1x0 d2x0 d5x0 d6x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 22 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 un ue ezr z0x0 z0x1 d0x0 d1x3 d2x0 d4x0
       ·rcases step53 r (1) with d5x0|d5x0
        ·rcases step53 p (88) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 23 ζ h.q.hc h.q.hL h.q.hX h.bi h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ezr z0x0 z0x1 d2x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi ut erz z0x0 z0x1 d1x0 d2x0 d3x0 d5x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.pos h.pay.pole.1 h.pay.floor ezr erz z0x0 z0x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.pos um ut ez erz az z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 27 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.pay.pole.1 ut ez ezr erz az hz.hw z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 28 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um ut uk cm hg ie gr z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 29 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv cm hg ie gr z0x1 z0x2
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 30 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um ut cm hg ie z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 2 ζ h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.pay.pos h.pay.pole.1 av cm hg ie ef z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 3 ζ h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um ut hg ie hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um ut hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um ut hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 31 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ur ie hs g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 3 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 7 ζ h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 uk ur cm ie hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 8 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1
   ·rcases step53 r (25) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 10 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 wax2 wax3 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 a (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 un av high.eq g0x0 wax0 wax1 wax2 wax3 d0x0 d2x0
      ·rcases step53 k (19) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 0 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 12 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 wax3 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 13 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 wax2 wax3 d1x1 d1x2
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 14 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·rcases step53 w (42) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d1x0 d3x0
     ·rcases step53 k (21) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 15 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.pay.pos um hg ie high.eq wax0 wax1 wax2 d1x1 d1x2 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.pay.pos uv hg high.eq wax0 wax1 wax2 d1x0 d1x1 d1x2 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 17 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 19 ζ h.q.hc h.q.hX h.q.hi h.bi ut ie lm high.w2 high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 20 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 20 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases splitGap53 h.modT (by decide) (6) with d1x0|d1x0
      ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi high.eq high.w2 g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0
        ·rcases step53 p (94) with d4x0|d4x0
         ·rcases step53 a (1) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 2 h.q.he.1 high.eq g0x0 wax0 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d5x0 d6x0
           ·rcases step53 k (34) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi ie high.eq high.w5 g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi ie high.eq high.w5 g0x0 wax1 eq7 d0x1 d1x0 d2x0 d4x0 d7x0
         ·rcases step53 k (34) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 24 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi ie high.eq high.w5 g0x0 wax0 wax1 d0x1 d2x0 d3x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi ie high.eq high.w2 g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
        ·rcases step53 r (22) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.hv.1 h.q.hv.2 hg ie lm d2x2 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.pay.floor uv lm high.eq g0x0 wax0 wax1 d0x1 d2x0 d3x0 d4x0
        ·rcases step53 T (25) with d4x0|d4x0
         ·rcases splitGap53 h.modT (by decide) (5) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi uv ie high.eq high.w5 g0x0 wax0 wax1 d0x1 d2x0 d3x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 d2x0 d4x0 d5x0
         ·rcases step53 k (34) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 0 h.q.hv.1 h.q.hv.2 ie high.w5 g0x0 wax0 d3x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor uv high.eq g0x0 wax1 eq7 d2x0 d3x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 29 ζ h.q.hc h.q.hL h.q.hX h.q.ha h.bi h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 d1x0 d2x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 k (34) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 d1x0 d2x0 d3x0 d4x0
         ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor high.eq g0x0 wax1 eq7 d1x0 d2x0 d3x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 un d1x0 d5x4
        ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 0 ζ h.q.hc h.q.hL h.q.hX h.bi h.pay.floor uv ie lm high.eq g0x0 wax0 wax1 d1x0 d3x0 d3x2 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.pay.floor uv ie high.eq high.w5 g0x0 wax0 wax1 d1x0 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi ut ie high.w2 g0x0 wax0 wax1 d0x0 d0x3 d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (239) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 3 ζ h.q.hc h.q.hL h.q.hX h.bi ut ie high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x0 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x3 d1x0 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi ut lm high.eq high.w5 g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 9 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av lm high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 11 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av lm high.w2 g0x0 g0x1 y d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 13 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm lm high.w2 g0x1 y
theorem pointP32_1_63:Rules53 .p 32 ⟨19181473,17303765,-16250221,4554853,8873374,-13427627,-4021337,0,625702,50,244304,2232034,-3624190,701408,44617,101233,523679⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 3 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 4 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un ue erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.pos av ezr erz z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz h.limit h.pay.pos ut ez z0x0 z0x1 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pos ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 17 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit h.pay.pole.1 re ut ez ezr erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 19 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit h.pay.pole.1 re ut ez ezr erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 20 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit h.pay.pole.1 re ut ez ezr erz z0x0 z0x1 d0x0 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.pos h.pay.floor av ezr erz z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz av erz az z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pos ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (62) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 26 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 27 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.limit ut z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d5x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 3 h.q.he.1 h.q.hv.2 z0x0 d0x0 d1x3 d2x0 d3x0 d3x1 vr
     ·rcases step53 a (2) with d3x0|d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 un ue ay ezr erz z0x0 z0x1 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 h.oddLimit ut ez ezr erz z0x0 z0x1 d1x3 d3x0 d4x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 29 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 r (1) with d5x0|d5x0
        ·rcases step53 p (88) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.hv.1 ez erz z0x0 d0x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz re ut erz z0x0 z0x1 d1x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 30 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d4x0 d5x0
    ·rcases step53 k (8) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 31 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit re ut ez erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·rcases step53 p (87) with d3x0|d3x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 0 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 re un ezr z0x0 z0x1 d0x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 p (86) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d5x0
        ·rcases step53 r (1) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 2 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d2x0 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut erz z0x0 z0x1 d1x0 d2x0 d5x0 d6x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 un ue ezr z0x0 z0x1 d0x0 d1x3 d2x0 d4x0
       ·rcases step53 r (1) with d5x0|d5x0
        ·rcases step53 p (88) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 4 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d2x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut erz z0x0 z0x1 d1x0 d2x0 d3x0 d5x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.pos h.pay.pole.1 h.pay.floor ezr erz az z0x0 z0x1 z0x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos um ut ez erz az z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ez ezr erz az hz.hw z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases splitMultiple53 hb0 (by decide) (-3) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 uk ez kwz z0x1 d1x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ez z0x1 d0x0 d1x0 d2x0 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 r (16) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d1x0 d2x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ay z0x1 d1x0 d2x0 d3x1 d4x0 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x0 d2x0 d5x0 ve
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kwz z0x1 d0x0 d1x0 d2x0 d5x0 d6x0
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ya d4x0 d6x1
        ·rcases step53 k (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d2x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d2x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ez z0x0 z0x1 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ez z0x0 z0x1 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d2x0 d3x1 d3x2 d3x3
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk z0x0 z0x1 d0x0 d2x0 d2x2 d3x1 d3x2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 16 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg z0x0 z0x1 z0x2 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases step53 k (16) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 9 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av cm ef her z0x0 z0x1 z0x2 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 10 ζ h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pos ut av cm her z0x0 z0x1 z0x2 d0x0 d1x0 d2x0
    ·rcases step53 r (33) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 hg z0x0 d0x0 d1x1 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 11 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 14 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 17 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos re ut ur ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 1 h.q.hv.1 h.b0 h.so d1x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 19 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d2x1
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 21 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 16 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (31) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hw g0x0 wax0 wax1 wax2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 5 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·rcases splitGap53 h.q.hp (by decide) (12) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 18 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 19 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 wax2 wax3 d0x0
   ·rcases step53 r (22) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 23 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 d0x1
     ·rcases step53 p (213) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3 d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 b (0) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 26 ζ h.q.hc h.q.hL h.q.hX h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 d0x3 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (34) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 6 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·rcases step53 p (209) with d3x0|d3x0
        ·rcases step53 a (3) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut high.eq g0x0 wax1 eq7 d0x0 d0x3 d1x0 d2x0 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d0x3 d1x0 d2x0 d4x0
        ·rcases step53 a (2) with d4x0|d4x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
          ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 h.q.he.2 h.q.ha hg high.eq eq7 d2x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 7 h.q.hi ay high.eq g0x0 d0x1 d0x2 d1x0 d5x0 d6x0
          ·rcases step53 r (22) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 4 ya hg high.eq eq7 d2x0 d5x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x3 d1x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm g0x0 wax1 eq7 d0x0 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 5 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d1x0 d1x1
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pos av lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 g0x1 y d1x0 d2x0 d2x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 8 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pos ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 9 ζ h.q.hL h.q.hX h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 9 ζ h.q.hL h.q.hX h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d2x1 d2x3
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 11 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 4 ζ h.q.hi h.bi h.so h.cz h.pay.pos ay high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
        ·rcases step53 r (64) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 23 ζ h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 5 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ay high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d3x0 d4x0 d6x0
        ·rcases step53 k (64) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 0 h.q.hv.1 h.b0 h.so ay high.eq g0x0 d0x0 d1x0 d4x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 24 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 8 h.q.hv.1 ay ie lm high.eq d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 8 h.q.hv.1 ay ie lm high.eq d4x0 d5x1
       ·rcases step53 k (64) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 3 h.q.hv.1 h.b0 h.so ya high.eq g0x0 d0x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 25 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 6 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ya high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 14 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d3x1 d3x2
     ·rcases splitGap53 h.q.hp (by decide) (32) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 15 ζ h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d2x1 d2x5 d3x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 16 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm lm la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
