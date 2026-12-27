import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5890677 (.v 3))) (.mul 6394885 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-4225125) (.sub (.v 7) (.v 5)))) (.mul 749309 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 59686 (.v 11))) (.mul 290323 (.v 12))) (.mul 277429 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 64) (.v 10)
private noncomputable def fr16:FQ.R:=.le (.mul 0 (.k 64)) (.v 13)
private noncomputable def fr17:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def fr18:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr21:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr22:FQ.R:=.le (.mul (-3) (.k 64)) (.v 13)
private noncomputable def fr23:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr24:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def fr25:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr26:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr27:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr28:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr30:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def fr31:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fr32:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr33:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr34:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5890677 (.v 3))) (.mul 6394885 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-4225125) (.sub (.v 7) (.v 5)))) (.mul 749309 (.v 8))) (.mul 9190608 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-2774238) (.v 14))) (.mul 20 (.v 10))) (.mul 59686 (.v 11))) (.mul 290323 (.v 12))) (.mul 277429 (.v 13))) (.k 0)
private noncomputable def fr35:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr36:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr37:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 8)
private noncomputable def fr38:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr39:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr40:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr41:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr42:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fr43:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr44:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr45:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr46:FQ.R:=.le (.add (.mul 2 (.v 14)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr47:FQ.R:=.le (.v 4) (.k 65)
private noncomputable def fr48:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 4)
private noncomputable def fr49:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr50:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr51:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr52:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr53:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fr54:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr55:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def fr56:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr57:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr58:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr59:FQ.R:=.le (.mul 1 (.k 64)) (.v 13)
private noncomputable def fr60:FQ.R:=.le (.v 15) (.mul 2 (.k 64))
private noncomputable def fr61:FQ.R:=.le (.v 16) (.mul 3 (.k 64))
private noncomputable def fr62:FQ.R:=.le (.k 64) (.v 12)
private noncomputable def fr63:FQ.R:=.le (.mul 6 (.k 64)) (.v 13)
private noncomputable def fr64:FQ.R:=.le (.v 15) (.mul 3 (.k 64))
private noncomputable def fr65:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr66:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr67:FQ.R:=.eq (.v 14) (.k 64)
private noncomputable def fr68:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr69:FQ.R:=.le (.mul 3 (.k 64)) (.v 12)
private noncomputable def fr70:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr71:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr72:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr73:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr74:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr75:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr76:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr77:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr78:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr79:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 12)
private noncomputable def fr80:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def fr81:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def fr82:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr83:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 11)
private noncomputable def fr84:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 64))) (.v 12)
private noncomputable def fr85:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 15))) (.v 13)
private noncomputable def fr86:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr87:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr88:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr89:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr90:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr91:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr92:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr93:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr94:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr95:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr96:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr97:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 15)) (.v 4))
private noncomputable def fr98:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr99:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr100:FQ.R:=.le (.v 7) (.k 76)
private noncomputable def fr101:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr102:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr103:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr104:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr105:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr106:FQ.R:=.eq (.v 3) (.k 64)
private noncomputable def fr107:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 4 (.k 64))
private noncomputable def fr108:FQ.R:=.le (.add (.k 76) (.k 1)) (.v 2)
private noncomputable def fr109:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr110:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr111:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr112:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr113:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr114:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr115:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr116:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr117:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr118:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr119:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr120:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr121:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr122:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fr123:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr124:FQ.R:=.le (.v 0) (.k 69)
private noncomputable def fr125:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def fr126:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr127:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr128:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr129:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def fr130:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 64))
private noncomputable def fr131:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fr132:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr133:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr134:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr135:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr136:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr137:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr138:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr139:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr140:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr141:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr142:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def fr143:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr144:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr145:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr146:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr147:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr148:FQ.R:=.le (.v 2) (.k 69)
private noncomputable def fr149:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr150:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr151:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def fr152:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr153:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def fr154:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.k 0)
private noncomputable def fr155:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 0))
private noncomputable def fr156:FQ.R:=.le (.sub (.v 7) (.v 8)) (.v 7)
private noncomputable def fr157:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr158:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 35 (.v 4))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr159:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def fr160:FQ.R:=.le (.v 9) (.k 1031)
private noncomputable def fr161:FQ.R:=.le (.v 5) (.k 86)
private noncomputable def fr162:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 7)
private noncomputable def fr163:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr164:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr165:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def fr166:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 0))
private noncomputable def fr167:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 4)) (.k 0)
private noncomputable def fr168:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr169:FQ.R:=.le (.v 2) (.k 86)
private noncomputable def fr170:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr171:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr172:FQ.R:=.eq (.v 14) (.mul 2 (.k 64))
private noncomputable def fr173:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr174:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def fr175:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def fr176:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr177:FQ.R:=.eq (.v 14) (.mul 3 (.k 64))
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr179:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def fr180:FQ.R:=.eq (.v 5) (.mul 3 (.k 64))
private noncomputable def fr181:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 64))
private noncomputable def fr182:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 64))
private noncomputable def fr183:FQ.R:=.le (.mul 2 (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr184:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr185:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr186:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 80652459 (.sub (.v 0) (.v 1))) (.mul 30323473 (.v 1))) (.mul (-47251074) (.v 2))) (.mul 19304718 (.v 3))) (.mul 19813251 (.sub (.v 4) (.v 5)))) (.mul (-39117368) (.v 6))) (.mul (-12163137) (.sub (.v 7) (.v 5)))) (.mul 2335810 (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 1257436 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 420693 (.v 11))) (.mul 664315 (.v 12))) (.mul 1019641 (.v 13))) (.k 0)
private noncomputable def fr187:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fr188:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr189:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr190:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr191:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr192:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr193:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr194:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr195:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr196:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.k 64))
private noncomputable def fr197:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 15))
private noncomputable def fr198:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.neg (.k 3)))
private noncomputable def fr199:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr200:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr201:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr202:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr203:FQ.R:=.le (.mul 64 (.add (.neg (.k 3)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr204:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr205:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr206:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr207:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr208:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr209:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fr210:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr211:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr212:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr213:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr214:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr215:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 80652459 (.sub (.v 0) (.v 1))) (.mul 30323473 (.v 1))) (.mul (-47251074) (.v 2))) (.mul 19304718 (.v 3))) (.mul 19813251 (.sub (.v 4) (.v 5)))) (.mul (-39117368) (.v 6))) (.mul (-12163137) (.sub (.v 7) (.v 5)))) (.mul 2335810 (.sub (.add (.sub (.v 15) (.v 16)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 1257436 (.v 8))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-9775631) (.v 14))) (.mul 20 (.v 10))) (.mul 420693 (.v 11))) (.mul 664315 (.v 12))) (.mul 1019641 (.v 13))) (.k 0)
private noncomputable def fr216:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr217:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr218:FQ.R:=.le (.v 3) (.k 32)
private noncomputable def fr219:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr220:FQ.R:=.le (.add (.k 32) (.k 1)) (.v 3)
private noncomputable def fr221:FQ.R:=.le (.mul 4 (.k 64)) (.v 14)
private noncomputable def fr222:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def fr223:FQ.R:=.le (.add (.mul 2 (.v 3)) (.v 4)) (.add (.v 2) (.v 1))
private noncomputable def fr224:FQ.R:=.le (.v 1) (.k 65)
private noncomputable def fr225:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 0)
private noncomputable def fr226:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 32))
private noncomputable def fr227:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr228:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 80652459 (.sub (.v 0) (.v 1))) (.mul 30323473 (.v 1))) (.mul (-47251074) (.v 2))) (.mul 19304718 (.v 3))) (.mul 19813251 (.sub (.v 4) (.v 5)))) (.mul (-39117368) (.v 6))) (.mul (-12163137) (.sub (.v 7) (.v 5)))) (.mul 2335810 (.sub (.add (.sub (.v 15) (.v 17)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 1257436 (.v 8))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-9775631) (.v 14))) (.mul 20 (.v 10))) (.mul 420693 (.v 11))) (.mul 664315 (.v 12))) (.mul 1019641 (.v 13))) (.k 0)
private noncomputable def fr229:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 17))
private noncomputable def fr230:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr231:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr232:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr233:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr234:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr235:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fr236:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 11)
private noncomputable def fr237:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr238:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr239:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr240:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr241:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 64))
private noncomputable def fr242:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 31))
private noncomputable def fr243:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr244:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def fr245:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr246:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr247:FQ.R:=.le (.v 7) (.k 83)
private noncomputable def fr248:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 7)
private noncomputable def fr249:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr250:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr251:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr252:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr253:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fr254:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def fr255:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr256:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr257:FQ.R:=.le (.v 2) (.k 68)
private noncomputable def fr258:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr259:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr260:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr261:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 3)
private noncomputable def fr262:FQ.R:=.eq (.v 4) (.mul 3 (.k 64))
private noncomputable def fr263:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 63))
private noncomputable def fr264:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr265:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def fr266:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def fr267:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr268:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr269:FQ.R:=.le (.v 7) (.k 256)
private noncomputable def fr270:FQ.R:=.eq (.v 7) (.mul 3 (.k 64))
private noncomputable def fr271:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 16 (.k 64))
private noncomputable def fr272:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr273:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr274:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr275:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 6)
private noncomputable def fr276:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr277:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr278:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr279:FQ.R:=.le (.v 3) (.k 128)
private noncomputable def fr280:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr232,fr72],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr71,fr72,fr73],[1,1,1]⟩,⟨[fr210,fr211,fr212],[1,1,1]⟩,⟨[fr71,fr225,fr226],[1,1,1]⟩,⟨[fr278,fr72,fr73],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr133,fr4,fr256,fr70,fr219],[3,2,1,1,2]⟩,⟨[fr133,fr4,fr70,fr256,fr219],[3,2,1,1,2]⟩]
private theorem frk2:FQ.allOk 4 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr105,fr106,fr107,fr108,fr109,fr110],[4,8,1,10,4,2]⟩,⟨[fr20,fr122,fr105,fr123,fr124,fr125],[4,8,(-4),1,4,8]⟩,⟨[fr122,fr222,fr223,fr109,fr110,fr224],[12,1,6,(-6),2,10]⟩,⟨[fr3,fr88,fr231,fr190,fr213,fr232],[4,1,1,1,2,3]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr133,fr2,fr137,fr149,fr138,fr150],[2,1,1,1,(-3),1]⟩,⟨[fr88,fr165,fr122,fr166,fr167,fr168,fr169],[1,1,4,(-2),1,1,3]⟩,⟨[fr152,fr137,fr170,fr138,fr150],[1,1,1,(-5),1]⟩,⟨[fr88,fr194,fr195,fr196,fr197],[4,4,4,1,4]⟩,⟨[fr133,fr88,fr134,fr6,fr249,fr250,fr251],[5,3,3,3,4,1,6]⟩,⟨[fr133,fr88,fr134,fr6,fr250,fr262,fr263],[5,3,3,3,1,(-4),6]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr133,fr134,fr135,fr136,fr137,fr138,fr139,fr140],[3,1,2,(-1),1,(-5),(-1),3]⟩,⟨[fr133,fr134,fr136,fr137,fr180,fr138,fr139,fr181],[3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[fr3,fr86,fr88,fr238,fr243,fr244,fr241,fr245],[14,4,2,2,2,6,1,2]⟩,⟨[fr133,fr19,fr153,fr136,fr137,fr180,fr267,fr263],[80,24,7,(-3),3,(-34),12,51]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr3,fr86,fr87,fr88,fr89,fr90,fr91,fr92,fr93],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr86,fr87,fr88,fr89,fr90,fr91,fr92,fr94],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr141,fr142,fr143,fr144,fr145,fr146,fr147,fr148],[14,4,12,8,3,6,6,12]⟩,⟨[fr88,fr151,fr152,fr153,fr136,fr154,fr155],[3,1,3,1,2,2,1]⟩,⟨[fr88,fr134,fr157,fr142,fr143,fr144,fr145,fr257],[12,8,4,4,12,8,3,12]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr237,fr3,fr86,fr1,fr88,fr238,fr239,fr240,fr241,fr242],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr3,fr88,fr238,fr240,fr270,fr271,fr272,fr273,fr274,fr275],[5,2,2,13,26,1,3,9,13,19]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr20,fr88,fr156,fr90,fr157,fr143,fr145,fr158,fr159,fr160,fr161],[19,21,45,80,21,(-40),10,1,45,1,100]⟩]
private theorem frk8:FQ.allOk 10 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,749309,5560224,1199,15675775,20,10002169760,5000000000,2169760,10115202,600,(-5890077),59686,290323,277429]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr15,fr16],[1,749309,5560224,1199,15675775,10002169760,5000000000,2169760,10115202,600,(-5890077),59686,290323,20,277429]⟩,⟨[fr0,fr1,fr17,fr18,fr19,fr2,fr20,fr4,fr5,fr6,fr7,fr8,fr9,fr21,fr22],[4,2997236,238744,1161292,2,22240896,2398,62703100,80,40008674244,20000000000,8676642,40463208,(-5890677),1109716]⟩,⟨[fr0,fr1,fr17,fr18,fr19,fr2,fr20,fr4,fr6,fr7,fr8,fr9,fr21,fr15,fr16],[4,2997236,238744,1161292,2,22240896,2398,62703100,40008674244,20000000000,8676642,40463208,(-5890677),80,1109716]⟩,⟨[fr0,fr1,fr17,fr18,fr19,fr2,fr20,fr4,fr5,fr6,fr7,fr8,fr9,fr23,fr24],[4,2997236,238744,1161292,2,22240896,2398,62703100,80,40008674244,20000000000,8676642,40463208,5890677,1109716]⟩,⟨[fr0,fr1,fr17,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr27,fr28,fr29,fr30,fr31],[4,2997236,238744,4811092,57890612,49215364,13487736,80,39991320960,20000000000,44328756,22166776,6394885,1161292,1109716]⟩,⟨[fr0,fr1,fr17,fr18,fr25,fr2,fr4,fr26,fr6,fr7,fr27,fr28,fr29,fr15,fr16],[4,2997236,238744,1161292,4811092,57890612,49215364,13487736,39991320960,20000000000,44328756,22166776,6394885,80,1109716]⟩,⟨[fr0,fr1,fr17,fr18,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr27,fr28,fr32,fr33],[4,2997236,238744,1161292,4811092,57890612,49215364,13487736,80,39991320960,20000000000,44328756,22166776,5285169,1109716]⟩]
private theorem frk9:FQ.allOk 14 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr34,fr17,fr18,fr2,fr35,fr4,fr26,fr5,fr6,fr7,fr36,fr37,fr38,fr39,fr40,fr33],[1,59686,290323,8841519,769575,12560366,3115409,20,10009772643,5000000000,11942403,749309,165886,2024929,3260240,277429]⟩,⟨[fr34,fr17,fr18,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr37,fr38,fr39,fr40,fr41,fr24],[4,238744,1161292,37418276,49215364,13487736,80,40033960072,20000000000,42639112,2997236,1689644,8099716,14067060,853191,1109716]⟩,⟨[fr34,fr18,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr37,fr42,fr43,fr12,fr24,fr44],[4,1161292,12377416,13561856,49215364,13487736,80,40035649716,20000000000,44328756,2997236,36233836,853191,238744,1109716,22166776]⟩,⟨[fr34,fr17,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr36,fr37,fr39,fr40,fr49,fr50,fr24],[4,238744,1161292,11798092,62704104,62703100,80,40089600660,20000000000,98279700,2997236,8099716,579324,40463208,5890677,1109716]⟩,⟨[fr34,fr1,fr2,fr20,fr65,fr4,fr5,fr6,fr7,fr66,fr51,fr67,fr68,fr69,fr63,fr70],[4,2997236,9863480,3898683,5890677,62703100,80,40003698376,20000000000,12377416,1706382,11096952,238744,1161292,1109716,91454172]⟩,⟨[fr34,fr1,fr2,fr4,fr26,fr5,fr74,fr38,fr75,fr67,fr68,fr69,fr63,fr76,fr77,fr78],[1,749309,11379498,12303841,3371934,20,5000000000,2447340,853191,2774238,59686,290323,277429,8634849,2169760,5541694]⟩,⟨[fr34,fr1,fr19,fr2,fr4,fr26,fr5,fr6,fr7,fr67,fr99,fr12,fr30,fr31,fr70,fr104],[4,2997236,9789360,35728632,49215364,13487736,80,39991320960,20000000000,11096952,853191,238744,1161292,1109716,44328756,22166776]⟩,⟨[fr34,fr1,fr17,fr19,fr2,fr4,fr26,fr5,fr6,fr7,fr67,fr111,fr13,fr16,fr113,fr70],[4,2997236,238744,9789360,35728632,49215364,13487736,80,39991320960,20000000000,11096952,853191,1161292,1109716,22166776,44328756]⟩,⟨[fr34,fr1,fr17,fr18,fr25,fr2,fr86,fr4,fr5,fr36,fr117,fr119,fr67,fr120,fr24,fr121],[12,8991708,716232,3483876,5348080,167807852,101085164,188109300,240,26037120,41929204,15892084,96859192,17672031,3329148,60000000000]⟩,⟨[fr34,fr1,fr17,fr18,fr19,fr2,fr4,fr5,fr74,fr7,fr119,fr67,fr120,fr24,fr70,fr164],[20,14986180,1193720,5806460,19039336,111204480,313515500,400,99978302400,21697600,40463208,217337592,29453385,5548580,491398500,83858408]⟩,⟨[fr34,fr1,fr17,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr36,fr117,fr119,fr67,fr24,fr171],[12,8991708,716232,3483876,5348080,66722688,188109300,240,120101085164,60000000000,127122284,41929204,15892084,96859192,3329148,17672031]⟩,⟨[fr34,fr17,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr36,fr117,fr119,fr172,fr173,fr31,fr176],[12,716232,3483876,5348080,66722688,188109300,240,120101085164,60000000000,127122284,41929204,15892084,87867484,(-8991708),3329148,17672031]⟩,⟨[fr34,fr17,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr36,fr117,fr119,fr177,fr178,fr31,fr184],[12,716232,3483876,5348080,66722688,188109300,240,120101085164,60000000000,127122284,41929204,15892084,90864720,2997236,3329148,17672031]⟩]
private theorem frk10:FQ.allOk 15 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr34,fr18,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr45,fr37,fr42,fr43,fr12,fr24,fr46,fr47],[28,8129044,86641912,161442912,300178792,138742908,560,280338205524,140000000000,132986268,20980652,209274524,28136715,1671208,7768012,132986268,66476348]⟩,⟨[fr34,fr18,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr45,fr37,fr43,fr12,fr24,fr46,fr48],[6,1741938,18566124,49543090,71798117,22256533,120,60057524432,30000000000,52318631,6074787,4495854,2292251,358116,1664574,6074787,23125519]⟩,⟨[fr34,fr1,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr42,fr51,fr12,fr30,fr55,fr53,fr56],[2,1498618,6188708,5927737,25460873,5890677,40,20017824858,10000000000,22164378,16618300,853191,119372,580646,5541694,554858,5541694]⟩,⟨[fr34,fr1,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr42,fr51,fr60,fr58,fr13,fr59,fr56],[2,1498618,6188708,5927737,25460873,5890677,40,20017824858,10000000000,22164378,16618300,853191,5541694,119372,580646,554858,5541694]⟩,⟨[fr34,fr1,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr42,fr51,fr64,fr58,fr62,fr63,fr56],[2,1498618,6188708,5927737,25460873,5890677,40,20017824858,10000000000,22164378,16618300,853191,5541694,119372,580646,554858,5541694]⟩,⟨[fr34,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr37,fr75,fr82,fr83,fr84,fr80,fr85,fr56],[1,3094354,7122424,12303841,3371934,20,10001448509,5000000000,3618269,749309,853191,3731960,59686,290323,1594539,277429,904867]⟩,⟨[fr34,fr1,fr18,fr3,fr86,fr26,fr5,fr6,fr7,fr42,fr38,fr95,fr96,fr97,fr43,fr12,fr24],[12,8991708,3483876,217411548,11092116,45345020,240,119973962880,60000000000,109473424,34249892,71382140,157409716,(-71382140),40691549,716232,3329148]⟩,⟨[fr34,fr1,fr17,fr18,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr42,fr38,fr95,fr97,fr98,fr22],[20,14986180,1193720,5806460,138922856,157409716,23105128,400,200084968228,100000000000,128363428,77515896,4613248,66500328,(-66500328),15349343,5548580]⟩,⟨[fr34,fr1,fr25,fr2,fr4,fr5,fr6,fr7,fr36,fr45,fr42,fr97,fr99,fr12,fr30,fr31,fr100],[4,2997236,12377416,62704104,62703100,80,40187885156,20000000000,49137452,49142248,87187544,(-49142248),(-5890677),238744,1161292,1109716,89605456]⟩,⟨[fr34,fr1,fr17,fr2,fr4,fr5,fr74,fr38,fr97,fr67,fr111,fr13,fr16,fr113,fr76,fr114,fr77],[4,2997236,238744,139932144,62703100,80,20000000000,77228040,40463208,92023368,(-5890677),1161292,1109716,89605456,21051660,40463208,8679040]⟩,⟨[fr34,fr1,fr18,fr2,fr115,fr4,fr5,fr6,fr7,fr116,fr97,fr117,fr67,fr118,fr12,fr16,fr70],[12,8991708,3483876,61374608,5348080,188109300,240,119973962880,60000000000,37132248,106048664,15340960,96859192,(-17672031),716232,3329148,233475260]⟩,⟨[fr34,fr1,fr18,fr25,fr2,fr4,fr5,fr74,fr97,fr117,fr67,fr118,fr12,fr16,fr76,fr114,fr77],[12,8991708,3483876,37132248,98506856,188109300,240,60000000000,31784168,89605456,96859192,(-17672031),716232,3329148,(-63582724),31784168,26037120]⟩,⟨[fr34,fr1,fr17,fr18,fr4,fr5,fr74,fr7,fr97,fr67,fr120,fr24,fr126,fr127,fr70,fr128,fr129],[4,2997236,238744,1161292,62703100,80,19995660480,4339520,65410494,141917940,5890677,1109716,34058442,31352052,66927648,16268246,90357780]⟩,⟨[fr34,fr1,fr17,fr18,fr2,fr115,fr4,fr5,fr74,fr7,fr97,fr67,fr24,fr130,fr127,fr70,fr131],[8,5994472,477488,2322584,100653376,14867748,125406200,160,39991320960,8679040,(-2490332),17213240,2219432,5978479,12377416,184181984,71039332]⟩,⟨[fr34,fr1,fr17,fr18,fr2,fr4,fr5,fr74,fr7,fr97,fr67,fr120,fr24,fr126,fr127,fr70,fr132],[4,2997236,238744,1161292,60238520,62703100,80,19995660480,4339520,20231604,51560160,5890677,1109716,18998812,1232792,97046908,28910644]⟩,⟨[fr34,fr1,fr17,fr18,fr2,fr4,fr5,fr74,fr38,fr97,fr67,fr120,fr24,fr76,fr114,fr77,fr132],[4,2997236,238744,1161292,139932144,62703100,80,20000000000,77228040,40463208,92023368,5890677,1109716,21051660,40463208,8679040,89605456]⟩,⟨[fr34,fr1,fr17,fr18,fr4,fr5,fr74,fr7,fr38,fr116,fr97,fr67,fr120,fr24,fr70,fr162,fr163],[4,2997236,238744,1161292,62703100,80,19995660480,4339520,12785928,25163344,75490032,61423640,5890677,1109716,85493772,35026824,26347784]⟩,⟨[fr34,fr17,fr18,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr38,fr95,fr97,fr172,fr173,fr31,fr174],[20,1193720,5806460,138922856,157409716,23105128,400,200084968228,100000000000,128363428,4613248,66500328,(-66500328),(-92502076),(-14986180),5548580,15349343]⟩,⟨[fr34,fr18,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr38,fr95,fr97,fr172,fr173,fr31,fr175,fr12],[20,5806460,138922856,157409716,23105128,400,200084968228,100000000000,128363428,4613248,66500328,(-66500328),(-92502076),(-14986180),5548580,15349343,1193720]⟩,⟨[fr34,fr17,fr18,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr38,fr95,fr97,fr177,fr178,fr31,fr179],[60,3581160,17419380,416768568,472229148,69315384,1200,600254904684,300000000000,385090284,13839744,199500984,(-199500984),(-262520048),14986180,16645740,46048029]⟩,⟨[fr34,fr2,fr4,fr26,fr5,fr6,fr7,fr116,fr95,fr97,fr117,fr177,fr178,fr31,fr12,fr30,fr70],[6,37915001,63264245,4553657,120,59986981440,30000000000,5447750,13118374,3224876,4453843,(-1693056),1498618,1664574,358116,1741938,58916054]⟩,⟨[fr34,fr2,fr4,fr5,fr74,fr38,fr97,fr177,fr178,fr31,fr182,fr12,fr30,fr76,fr114,fr77,fr183],[12,419796432,188109300,240,60000000000,231684120,121389624,270075632,2997236,3329148,(-17672031),716232,3483876,63154980,121389624,26037120,268816368]⟩,⟨[fr34,fr17,fr18,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr45,fr37,fr97,fr117,fr185,fr31],[6,358116,1741938,18566124,43362751,76382619,17672031,120,60017656742,30000000000,7663430,7670624,1304180,(-7670624),15349343,3191674,1664574]⟩,⟨[fr186,fr1,fr3,fr4,fr26,fr5,fr6,fr187,fr27,fr8,fr9,fr11,fr12,fr13,fr14,fr121],[1,1257436,31747585,49947325,381661,20,3741816,2335810,762721,8031775,30322872,(-18541396),420693,664315,1019641,5004671620]⟩,⟨[fr186,fr1,fr2,fr4,fr26,fr5,fr74,fr188,fr7,fr187,fr8,fr11,fr12,fr13,fr14,fr189],[1,1257436,9344903,39839701,10489285,20,5001157720,36470401,3513900,2335810,2646967,1673852,420693,664315,1019641,20977969]⟩,⟨[fr186,fr1,fr25,fr3,fr4,fr5,fr74,fr7,fr187,fr27,fr9,fr11,fr12,fr13,fr14,fr190],[1,1257436,6505131,16829018,50328986,20,4998510753,6160867,2335810,1144382,31467855,(-19304718),420693,664315,1019641,7650114]⟩,⟨[fr186,fr1,fr25,fr2,fr3,fr4,fr5,fr74,fr7,fr191,fr9,fr11,fr12,fr13,fr14,fr192,fr193],[1,1257436,9985323,1191428,11013016,50328986,20,4998510753,6160867,2335810,29132045,3002940,420693,664315,1019641,22307658,12321734]⟩,⟨[fr186,fr1,fr3,fr4,fr26,fr6,fr187,fr27,fr8,fr9,fr11,fr12,fr13,fr15,fr16,fr121],[1,1257436,31747585,49947325,381661,3741816,2335810,762721,8031775,30322872,(-18541396),420693,664315,20,1019641,5004671620]⟩,⟨[fr186,fr1,fr2,fr4,fr26,fr74,fr188,fr7,fr187,fr8,fr11,fr12,fr13,fr15,fr16,fr189],[1,1257436,9344903,39839701,10489285,5001157720,36470401,3513900,2335810,2646967,1673852,420693,664315,20,1019641,20977969]⟩,⟨[fr186,fr1,fr25,fr3,fr4,fr74,fr7,fr187,fr27,fr9,fr11,fr12,fr13,fr15,fr16,fr190],[1,1257436,6505131,16829018,50328986,4998510753,6160867,2335810,1144382,31467855,(-19304718),420693,664315,20,1019641,7650114]⟩,⟨[fr186,fr1,fr25,fr2,fr3,fr4,fr74,fr7,fr191,fr9,fr11,fr12,fr13,fr15,fr16,fr192,fr193],[1,1257436,9985323,1191428,11013016,50328986,4998510753,6160867,2335810,29132045,3002940,420693,664315,20,1019641,22307658,12321734]⟩,⟨[fr186,fr1,fr17,fr18,fr3,fr20,fr4,fr5,fr188,fr6,fr7,fr187,fr27,fr9,fr21,fr22],[2,2514872,841386,1328630,33658036,2289966,100657972,40,13010262,19994043012,10009343240,4671620,2288764,62935710,(-9652359),2039282]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr186,fr1,fr17,fr18,fr3,fr20,fr4,fr188,fr6,fr7,fr187,fr27,fr9,fr21,fr15,fr16],[2,2514872,841386,1328630,33658036,2289966,100657972,13010262,19994043012,10009343240,4671620,2288764,62935710,(-9652359),40,2039282]⟩,⟨[fr186,fr1,fr17,fr18,fr3,fr20,fr4,fr5,fr188,fr6,fr7,fr187,fr27,fr9,fr23,fr24],[2,2514872,841386,1328630,33658036,2289966,100657972,40,13010262,19994043012,10009343240,4671620,2288764,62935710,9652359,2039282]⟩,⟨[fr186,fr1,fr17,fr25,fr3,fr4,fr5,fr6,fr7,fr187,fr27,fr10,fr28,fr29,fr30,fr31],[4,5029744,1682772,121291488,97916528,201315944,80,39988086024,20018686480,9343240,35177984,125871420,30600456,19813251,2657260,4078564]⟩,⟨[fr186,fr1,fr17,fr18,fr25,fr3,fr4,fr6,fr7,fr187,fr27,fr10,fr28,fr29,fr15,fr16],[4,5029744,1682772,2657260,121291488,97916528,201315944,39988086024,20018686480,9343240,35177984,125871420,30600456,19813251,80,4078564]⟩,⟨[fr186,fr1,fr17,fr18,fr25,fr3,fr4,fr26,fr5,fr6,fr7,fr187,fr27,fr28,fr33,fr198],[4,5029744,1682772,2657260,121291488,14002248,159358804,41957140,80,39988086024,20018686480,9343240,35177984,72557596,4078564,15734687]⟩,⟨[fr186,fr1,fr17,fr18,fr2,fr4,fr26,fr5,fr199,fr200,fr191,fr27,fr201,fr33,fr202,fr203,fr121],[32,40237952,13462176,21258080,868687576,1416259948,194267604,640,23923756,322524220,74745920,711040196,50822164,32628512,540715580,9301399,160149491840]⟩,⟨[fr186,fr1,fr17,fr18,fr2,fr35,fr4,fr5,fr74,fr7,fr187,fr33,fr202,fr203,fr70,fr204],[4,5029744,1682772,2657260,121291488,2404,201315944,80,19994043012,24643468,9343240,4078564,156469472,23382681,189004296,125869016]⟩,⟨[fr186,fr1,fr17,fr18,fr3,fr86,fr26,fr5,fr74,fr7,fr191,fr27,fr32,fr33,fr205,fr206,fr207],[4,5029744,1682772,2657260,897597476,124868524,201315944,80,19994043012,24643468,246160012,156469472,15734687,4078564,246160012,236816772,724236424]⟩,⟨[fr186,fr1,fr17,fr18,fr86,fr4,fr5,fr74,fr187,fr10,fr32,fr33,fr202,fr76,fr77,fr208],[4,5029744,1682772,2657260,4577528,201315944,80,20018686480,9343240,125871420,8084573,4078564,30600456,(-67316072),49286936,125869016]⟩,⟨[fr186,fr1,fr17,fr18,fr2,fr4,fr5,fr74,fr7,fr28,fr33,fr202,fr203,fr209,fr204,fr70],[4,5029744,1682772,2657260,121291488,201315944,80,19994043012,24643468,2404,4078564,156469472,23382681,9343240,125871420,189004296]⟩,⟨[fr186,fr1,fr17,fr18,fr3,fr4,fr26,fr5,fr74,fr7,fr27,fr32,fr33,fr209,fr207,fr213],[4,5029744,1682772,2657260,522991904,62434262,138881682,80,19994043012,24643468,156469472,15734687,4078564,9343240,169482138,121291488]⟩,⟨[fr186,fr1,fr17,fr18,fr2,fr4,fr26,fr5,fr74,fr7,fr27,fr32,fr33,fr209,fr207,fr214],[4,5029744,1682772,2657260,261495952,193182238,8133706,80,19994043012,24643468,156469472,15734687,4078564,9343240,38734162,140204464]⟩,⟨[fr186,fr1,fr17,fr18,fr25,fr88,fr4,fr26,fr5,fr74,fr7,fr191,fr27,fr32,fr33,fr192,fr193],[3,3772308,1262079,1992945,92127062,57931371,179786284,29132045,60,14995532259,18482601,7007430,25225042,28325327,3058923,125187064,66097247]⟩]
private theorem frk12:FQ.allOk 16 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr34,fr1,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr45,fr42,fr51,fr12,fr30,fr52,fr53,fr54],[10,7493090,30943540,51805461,127304365,29453385,200,100111291066,50000000000,33238174,33250164,38757948,15349343,596860,2903230,8312541,2774290,8312541]⟩,⟨[fr34,fr1,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr45,fr42,fr51,fr57,fr58,fr13,fr59,fr54],[10,7493090,30943540,51805461,127304365,29453385,200,100111291066,50000000000,33238174,33250164,38757948,15349343,8312541,596860,2903230,2774290,8312541]⟩,⟨[fr34,fr1,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr45,fr42,fr51,fr61,fr58,fr62,fr63,fr54],[10,7493090,30943540,51805461,127304365,29453385,200,100111291066,50000000000,33238174,33250164,38757948,15349343,8312541,596860,2903230,2774290,8312541]⟩,⟨[fr34,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr45,fr37,fr51,fr12,fr30,fr79,fr80,fr81,fr54],[10,30943540,51805461,127304365,29453385,200,100111291066,50000000000,33238174,33250164,7493090,15349343,596860,139269,2763961,46251038,2774290,8312541]⟩,⟨[fr34,fr1,fr25,fr3,fr88,fr5,fr6,fr7,fr101,fr102,fr42,fr95,fr97,fr99,fr12,fr30,fr31,fr103],[8,5994472,96358328,54255008,1004,160,79982641920,40000000000,44480788,44480788,192174876,62703602,(-107184390),19570447,477488,2322584,2219432,134307098]⟩,⟨[fr34,fr1,fr17,fr25,fr2,fr4,fr5,fr6,fr7,fr101,fr102,fr42,fr95,fr97,fr111,fr13,fr16,fr112],[8,5994472,477488,42103320,27128508,27126500,160,79982641920,40000000000,17353284,17353284,110792364,49139850,(-66493134),12788571,2322584,2219432,66488338]⟩,⟨[fr34,fr1,fr17,fr18,fr25,fr2,fr4,fr5,fr74,fr7,fr101,fr102,fr97,fr67,fr24,fr130,fr70,fr131],[4,2997236,238744,1161292,12377416,62704104,62703100,80,19995660480,4339520,4339520,4339520,(-4339520),2417912,1109716,5310005,98279700,44802728]⟩,⟨[fr215,fr17,fr18,fr25,fr86,fr35,fr4,fr26,fr5,fr6,fr7,fr36,fr101,fr37,fr42,fr33,fr44],[1,420693,664315,39117318,8794496,7214136,42244413,8084573,20,10003139792,5004671620,6118286,2335810,1257436,22951179,1019641,15734687]⟩,⟨[fr215,fr17,fr18,fr25,fr3,fr115,fr88,fr4,fr26,fr5,fr6,fr7,fr101,fr37,fr42,fr216,fr33,fr46],[10,4206930,6643150,391173180,92175852,108836394,20891434,383009646,141171648,200,99970215060,50046716200,23358100,12574360,132490838,12127619,10196410,108836394]⟩,⟨[fr215,fr17,fr18,fr25,fr3,fr86,fr4,fr26,fr5,fr6,fr7,fr101,fr37,fr42,fr41,fr24,fr44],[1,420693,664315,39117318,3500562,8794496,39839701,10489285,20,9997021506,5004671620,2335810,1257436,27760603,418463,1019641,18139399]⟩,⟨[fr215,fr17,fr18,fr25,fr3,fr115,fr88,fr4,fr26,fr5,fr6,fr7,fr101,fr37,fr42,fr41,fr24,fr46],[10,4206930,6643150,391173180,92175852,108836394,20891434,383009646,141171648,200,99970215060,50046716200,23358100,12574360,132490838,22324029,10196410,108836394]⟩,⟨[fr215,fr18,fr25,fr3,fr86,fr4,fr26,fr5,fr6,fr7,fr101,fr37,fr42,fr43,fr12,fr24,fr44],[1,664315,39117318,3500562,8794496,39839701,10489285,20,9997021506,5004671620,2335810,1257436,27760603,418463,420693,1019641,18139399]⟩,⟨[fr215,fr1,fr18,fr2,fr3,fr5,fr6,fr7,fr101,fr217,fr40,fr43,fr12,fr24,fr67,fr218,fr147],[4,5029744,2657260,70872204,62733336,80,39988086024,20018686480,9343240,62934408,93534864,(-19304067),1682772,4078564,39102524,125866212,138381536]⟩,⟨[fr215,fr1,fr18,fr25,fr4,fr5,fr6,fr7,fr101,fr40,fr49,fr43,fr12,fr24,fr70,fr67,fr219],[2,2514872,1328630,62934408,161304918,40,19994043012,10009343240,4671620,15300228,62935710,(-9652359),841386,2039282,94502148,19551262,60646946]⟩,⟨[fr215,fr1,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr101,fr40,fr43,fr12,fr24,fr70,fr67,fr220],[4,5029744,2657260,125868816,121293892,201315944,80,39988086024,20018686480,9343240,30600456,12163137,1682772,4078564,189004296,39102524,125871420]⟩,⟨[fr215,fr18,fr25,fr2,fr3,fr115,fr4,fr26,fr5,fr6,fr7,fr101,fr43,fr12,fr24,fr46,fr172,fr173],[10,6643150,391173180,20891434,92175852,108836394,362118212,141171648,200,99970215060,50046716200,23358100,22324029,4206930,10196410,108836394,(-132490838),(-12574360)]⟩,⟨[fr215,fr18,fr25,fr2,fr3,fr115,fr4,fr26,fr5,fr6,fr7,fr101,fr43,fr12,fr24,fr46,fr177,fr178],[30,19929450,1173519540,62674302,276527556,326509182,1086354636,423514944,600,299910645180,150140148600,70074300,66972087,12620790,30589230,326509182,(-384898154),12574360]⟩,⟨[fr215,fr18,fr25,fr2,fr3,fr115,fr4,fr26,fr5,fr6,fr7,fr101,fr43,fr12,fr24,fr46,fr221,fr185],[10,6643150,391173180,20891434,92175852,108836394,362118212,141171648,200,99970215060,50046716200,23358100,22324029,4206930,10196410,108836394,119916478,12574360]⟩,⟨[fr215,fr1,fr18,fr25,fr2,fr4,fr26,fr5,fr74,fr101,fr43,fr12,fr24,fr76,fr77,fr67,fr227],[1,1257436,664315,20977919,9344903,39839701,10489285,20,5004671620,2335810,418463,420693,1019641,5293934,12321734,9775631,18139399]⟩,⟨[fr215,fr18,fr25,fr2,fr4,fr26,fr5,fr74,fr101,fr43,fr12,fr24,fr46,fr76,fr114,fr77,fr172,fr173],[10,6643150,391173180,20891434,362118212,141171648,200,50046716200,23358100,22324029,4206930,10196410,108836394,(-92175852),(-108836394),123217340,(-132490838),(-12574360)]⟩,⟨[fr215,fr18,fr25,fr2,fr4,fr26,fr5,fr74,fr101,fr43,fr12,fr24,fr46,fr76,fr114,fr77,fr177,fr178],[30,19929450,1173519540,62674302,1086354636,423514944,600,150140148600,70074300,66972087,12620790,30589230,326509182,(-276527556),(-326509182),369652020,(-384898154),12574360]⟩,⟨[fr215,fr18,fr25,fr2,fr4,fr26,fr5,fr74,fr101,fr43,fr12,fr24,fr46,fr76,fr114,fr77,fr221,fr185],[10,6643150,391173180,20891434,362118212,141171648,200,50046716200,23358100,22324029,4206930,10196410,108836394,(-92175852),(-108836394),123217340,119916478,12574360]⟩,⟨[fr215,fr17,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr36,fr101,fr37,fr217,fr39,fr49,fr50,fr24],[1,420693,664315,38249237,27719230,49460905,20,10040800256,5004671620,43778750,2335810,1257436,868081,8518195,27995531,4392139,1019641]⟩,⟨[fr215,fr1,fr2,fr20,fr4,fr5,fr188,fr6,fr7,fr101,fr75,fr67,fr68,fr69,fr63,fr70,fr204],[1,1257436,30323473,651,50328986,20,39117318,9997021506,5004671620,2335810,(-19304718),9775631,420693,664315,1019641,47251074,31467855]⟩,⟨[fr215,fr1,fr25,fr26,fr5,fr188,fr6,fr7,fr101,fr75,fr67,fr68,fr69,fr63,fr70,fr147,fr233],[1,1257436,20977919,10489285,20,18139399,9997021506,5004671620,2335810,1673852,9775631,420693,664315,1019641,5293934,39839701,49184604]⟩,⟨[fr215,fr1,fr25,fr2,fr5,fr6,fr7,fr101,fr75,fr67,fr68,fr69,fr63,fr70,fr207,fr147,fr214],[1,1257436,39117318,80652459,20,9997021506,5004671620,2335810,19813251,9775631,420693,664315,1019641,47251074,7650114,50328986,39117969]⟩,⟨[fr215,fr1,fr4,fr5,fr188,fr6,fr7,fr101,fr38,fr75,fr67,fr68,fr69,fr63,fr70,fr219,fr234],[1,1257436,80653110,20,39117969,9997021506,5004671620,2335810,651,(-19304718),9775631,420693,664315,1019641,47250423,30324124,31467855]⟩,⟨[fr215,fr1,fr25,fr3,fr86,fr4,fr26,fr5,fr6,fr7,fr101,fr75,fr67,fr68,fr69,fr63,fr235],[2,2514872,78234636,79558720,17588992,61540003,39117969,40,19994043012,10009343240,4671620,39626502,19551262,841386,1328630,2039282,54418197]⟩,⟨[fr215,fr1,fr25,fr2,fr4,fr26,fr5,fr74,fr101,fr51,fr67,fr68,fr69,fr63,fr76,fr77,fr78],[1,1257436,20977919,8507977,40676627,9652359,20,5004671620,2335810,836926,9775631,420693,664315,1019641,5293934,12321734,18139399]⟩,⟨[fr215,fr1,fr17,fr18,fr25,fr3,fr88,fr4,fr26,fr5,fr6,fr7,fr101,fr42,fr95,fr97,fr98,fr22],[10,12574360,4206930,6643150,282336786,92175852,20891434,274173252,32335254,200,99970215060,50046716200,23358100,119916478,108836394,(-108836394),22324029,10196410]⟩,⟨[fr215,fr1,fr25,fr3,fr86,fr4,fr5,fr6,fr7,fr101,fr42,fr95,fr97,fr99,fr12,fr30,fr31,fr103],[4,5029744,125868816,67316072,4577528,75444524,80,39988086024,20018686480,9343240,86768896,62935710,(-62935710),12163137,1682772,2657260,4078564,32335254]⟩,⟨[fr215,fr1,fr25,fr88,fr4,fr26,fr5,fr6,fr7,fr36,fr246,fr97,fr67,fr99,fr12,fr30,fr31,fr104],[3,3772308,51254707,32706329,154561242,29132045,60,30016289560,15014014860,25225042,7007430,7007430,43341753,87484,1262079,1992945,3058923,66097247]⟩]
private theorem frk13:FQ.allOk 17 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr215,fr1,fr17,fr25,fr3,fr88,fr4,fr5,fr6,fr7,fr101,fr42,fr95,fr97,fr111,fr13,fr16,fr247],[1,1257436,420693,26077995,4906218,4244827,28495167,20,9997021506,5004671620,2335810,16303015,13039323,(-13039323),1693482,664315,1019641,5389209]⟩,⟨[fr215,fr1,fr17,fr25,fr3,fr4,fr26,fr5,fr6,fr7,fr101,fr38,fr67,fr111,fr13,fr16,fr248],[4,5029744,1682772,191647256,159117440,123080006,78235938,80,39988086024,20018686480,9343240,35177984,39102524,19813251,2657260,4078564,108836394]⟩,⟨[fr215,fr1,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr101,fr246,fr116,fr97,fr117,fr67,fr118,fr12,fr16],[4,5029744,2657260,133037593,3747781,201315944,80,39988086024,20018686480,1017931,8325309,23431679,78620346,47251074,102616500,(-19304718),1682772,4078564]⟩,⟨[fr215,fr1,fr17,fr18,fr25,fr86,fr4,fr5,fr36,fr45,fr246,fr116,fr97,fr117,fr67,fr120,fr24,fr121],[18,22633848,7572474,11957670,576917522,4886632,905921748,360,142794204,26332336,42044580,127194202,397294850,169126540,461774250,86871231,18353538,90084089160]⟩,⟨[fr215,fr1,fr17,fr18,fr4,fr5,fr74,fr7,fr101,fr116,fr97,fr67,fr120,fr24,fr252,fr70,fr253,fr254],[24,30178464,10096632,15943560,1207895664,480,119964258072,147860808,56059440,242587784,984075908,1232415824,173040155,24471384,696227848,1134025776,256312556,228847388]⟩,⟨[fr215,fr1,fr17,fr18,fr25,fr2,fr115,fr4,fr5,fr74,fr7,fr101,fr97,fr67,fr24,fr130,fr70,fr131],[2,2514872,841386,1328630,78234636,60646946,7650114,100657972,40,9997021506,12321734,4671620,(-7650114),4251034,2039282,7994097,94502148,70585824]⟩,⟨[fr215,fr1,fr17,fr18,fr25,fr4,fr5,fr74,fr7,fr101,fr97,fr67,fr120,fr24,fr126,fr127,fr70,fr255],[2,2514872,841386,1328630,34321433,100657972,40,9997021506,12321734,4671620,15878494,51308250,9652359,2039282,16733743,30323473,64178675,31178722]⟩,⟨[fr215,fr1,fr17,fr18,fr25,fr2,fr4,fr5,fr74,fr101,fr97,fr117,fr67,fr120,fr24,fr76,fr114,fr77],[2,2514872,841386,1328630,78234636,13589730,100657972,40,10009343240,4671620,15878494,47057216,51308250,9652359,2039282,(-93726716),15878494,24643468]⟩,⟨[fr215,fr1,fr17,fr18,fr25,fr2,fr115,fr5,fr74,fr7,fr101,fr97,fr67,fr24,fr130,fr70,fr147,fr131],[2,2514872,841386,1328630,78234636,161304918,7650114,40,9997021506,12321734,4671620,(-7650114),4251034,2039282,7994097,94502148,100657972,70585824]⟩,⟨[fr215,fr1,fr17,fr18,fr4,fr5,fr74,fr7,fr38,fr116,fr97,fr67,fr24,fr130,fr258,fr259,fr260,fr261],[36,45267696,15144948,23915340,1811843496,720,179946387108,221791212,1066717516,296573416,614316144,394261340,36707076,24740223,275404104,634321148,84089160,793930740]⟩,⟨[fr215,fr1,fr17,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr101,fr246,fr116,fr97,fr117,fr67,fr24,fr171],[4,5029744,1682772,2657260,133037593,3747781,201315944,80,39988086024,20018686480,1017931,8325309,23431679,78620346,47251074,102616500,4078564,19304718]⟩,⟨[fr215,fr17,fr18,fr25,fr2,fr3,fr4,fr26,fr5,fr6,fr7,fr101,fr95,fr97,fr172,fr173,fr31,fr174],[10,4206930,6643150,282336786,20891434,92175852,253281818,32335254,200,99970215060,50046716200,23358100,108836394,(-108836394),(-132490838),(-12574360),10196410,22324029]⟩,⟨[fr215,fr18,fr25,fr2,fr3,fr4,fr26,fr5,fr6,fr7,fr101,fr95,fr97,fr172,fr173,fr31,fr175,fr12],[10,6643150,282336786,20891434,92175852,253281818,32335254,200,99970215060,50046716200,23358100,108836394,(-108836394),(-132490838),(-12574360),10196410,22324029,4206930]⟩,⟨[fr215,fr17,fr18,fr25,fr86,fr4,fr5,fr6,fr7,fr101,fr116,fr97,fr117,fr172,fr173,fr31,fr70,fr176],[2,841386,1328630,62356142,2288764,100657972,40,19994043012,10009343240,4671620,15878494,47635482,15300228,48793378,(-2514872),2039282,31012472,9652359]⟩,⟨[fr215,fr17,fr18,fr25,fr2,fr4,fr26,fr5,fr74,fr101,fr97,fr172,fr173,fr31,fr76,fr114,fr77,fr174],[10,4206930,6643150,391173180,20891434,362118212,141171648,200,50046716200,23358100,(-108836394),(-132490838),(-12574360),10196410,(-92175852),(-108836394),123217340,22324029]⟩,⟨[fr215,fr18,fr25,fr2,fr4,fr26,fr5,fr74,fr101,fr97,fr172,fr173,fr31,fr76,fr114,fr77,fr175,fr12],[10,6643150,391173180,20891434,362118212,141171648,200,50046716200,23358100,(-108836394),(-132490838),(-12574360),10196410,(-92175852),(-108836394),123217340,22324029,4206930]⟩,⟨[fr215,fr17,fr18,fr25,fr2,fr4,fr5,fr74,fr101,fr97,fr117,fr172,fr173,fr31,fr76,fr114,fr77,fr176],[2,841386,1328630,78234636,13589730,100657972,40,10009343240,4671620,15878494,47057216,48793378,(-2514872),2039282,(-93726716),15878494,24643468,9652359]⟩,⟨[fr215,fr17,fr18,fr25,fr3,fr88,fr4,fr26,fr5,fr6,fr7,fr101,fr95,fr97,fr177,fr178,fr31,fr179],[30,12620790,19929450,847010358,276527556,62674302,822519756,97005762,600,299910645180,150140148600,70074300,326509182,(-326509182),(-384898154),12574360,30589230,66972087]⟩,⟨[fr215,fr25,fr4,fr26,fr5,fr45,fr101,fr116,fr95,fr97,fr177,fr178,fr31,fr182,fr12,fr30,fr70,fr121],[6,185688966,214217140,31509760,120,24643468,14014860,20891434,28123508,9907326,(-10127042),2514872,6117846,859557,2524158,3985890,20329904,30028029720]⟩,⟨[fr215,fr3,fr4,fr5,fr74,fr7,fr101,fr38,fr117,fr177,fr178,fr31,fr182,fr12,fr30,fr264,fr265],[6,478588368,301973916,120,29991064518,36965202,14014860,6866292,188807130,53624042,2514872,6117846,(-28957077),2524158,3985890,241570200,384476646]⟩,⟨[fr215,fr25,fr4,fr5,fr74,fr7,fr101,fr246,fr97,fr177,fr178,fr31,fr182,fr12,fr30,fr70,fr127,fr266],[6,52763070,301973916,120,29991064518,36965202,7148568,6866292,97836711,249297464,2514872,6117846,(-28957077),2524158,3985890,192536025,90970419,150603687]⟩,⟨[fr215,fr2,fr5,fr74,fr7,fr101,fr97,fr177,fr178,fr31,fr182,fr12,fr30,fr70,fr268,fr147,fr264,fr269],[6,483922566,120,29991064518,36965202,14014860,(-3906),53616230,2514872,6117846,(-28957077),2524158,3985890,283510350,3906,301973916,234711720,188814942]⟩,⟨[fr215,fr2,fr5,fr74,fr7,fr246,fr97,fr177,fr178,fr31,fr182,fr12,fr30,fr70,fr276,fr147,fr277,fr127],[6,233331050,120,29991064518,36965202,14014860,47635482,148895006,2514872,6117846,(-28957077),2524158,3985890,158214592,15879796,301973916,107551026,141171648]⟩,⟨[fr215,fr25,fr3,fr26,fr5,fr74,fr7,fr116,fr177,fr178,fr31,fr182,fr12,fr30,fr147,fr277,fr260,fr279],[84,2871443508,3406340376,1843857648,1680,419874903252,517512828,414411204,(-906908228),35208208,85649844,(-205538535),35338212,55802460,2383777176,1243233612,196208040,2888273124]⟩,⟨[fr215,fr25,fr2,fr5,fr74,fr7,fr97,fr177,fr178,fr31,fr182,fr12,fr30,fr70,fr147,fr277,fr260,fr280],[6,234703908,483914754,120,29991064518,36965202,(-22950342),7723358,2514872,6117846,23982291,2524158,3985890,283506444,301973916,22950342,14014860,211757472]⟩,⟨[fr215,fr3,fr86,fr26,fr5,fr74,fr7,fr246,fr38,fr116,fr97,fr177,fr178,fr31,fr182,fr12,fr30,fr258],[6,1367075376,294592690,301973916,120,29991064518,36965202,14014860,148093466,6893054,(-341210298),(-656368770),2514872,6117846,122029881,2524158,3985890,375904320]⟩,⟨[fr215,fr25,fr2,fr4,fr5,fr74,fr101,fr97,fr117,fr177,fr178,fr31,fr182,fr12,fr30,fr76,fr114,fr77],[6,234703908,40769190,301973916,120,30028029720,14014860,47635482,141171648,148895006,2514872,6117846,(-28957077),2524158,3985890,(-281180148),47635482,73930404]⟩,⟨[fr215,fr17,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr101,fr246,fr116,fr97,fr117,fr177,fr178,fr31,fr184],[12,5048316,7971780,399112779,11243343,603947832,240,119964258072,60056059440,3053793,24975927,70295037,235861038,141753222,297790012,5029744,12235692,57914154]⟩,⟨[fr215,fr17,fr18,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr101,fr116,fr95,fr97,fr117,fr221,fr185,fr31],[4,1682772,2657260,115623278,3747781,132422381,8325309,80,39988086024,20018686480,9343240,10561867,30284127,1401474,8641638,341996,5029744,4078564]⟩]
private theorem frk14:FQ.allOk 17 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr228,fr1,fr25,fr3,fr115,fr4,fr26,fr5,fr6,fr7,fr229,fr42,fr75,fr51,fr12,fr30,fr52,fr53,fr54],[20,25148720,782346360,184351704,217672788,766019292,240560428,400,199940430120,100093432400,46716200,239832956,95026496,41782868,8413860,13286300,54418197,20392820,54418197]⟩,⟨[fr228,fr1,fr25,fr3,fr86,fr4,fr26,fr5,fr6,fr7,fr229,fr42,fr75,fr12,fr30,fr52,fr53,fr230],[2,2514872,78234636,7001124,17588992,79679402,20978570,40,19994043012,10009343240,4671620,53006334,3347704,841386,1328630,18139399,2039282,18139399]⟩,⟨[fr228,fr1,fr25,fr3,fr115,fr4,fr26,fr5,fr6,fr7,fr229,fr42,fr75,fr51,fr57,fr58,fr13,fr59,fr54],[20,25148720,782346360,184351704,217672788,766019292,240560428,400,199940430120,100093432400,46716200,239832956,95026496,41782868,54418197,8413860,13286300,20392820,54418197]⟩,⟨[fr228,fr1,fr25,fr3,fr86,fr4,fr26,fr5,fr6,fr7,fr229,fr42,fr75,fr57,fr58,fr13,fr59,fr230],[2,2514872,78234636,7001124,17588992,79679402,20978570,40,19994043012,10009343240,4671620,53006334,3347704,18139399,841386,1328630,2039282,18139399]⟩,⟨[fr228,fr1,fr25,fr3,fr115,fr4,fr26,fr5,fr6,fr7,fr229,fr42,fr75,fr51,fr61,fr58,fr62,fr63,fr54],[20,25148720,782346360,184351704,217672788,766019292,240560428,400,199940430120,100093432400,46716200,239832956,95026496,41782868,54418197,8413860,13286300,20392820,54418197]⟩,⟨[fr228,fr1,fr25,fr3,fr86,fr4,fr26,fr5,fr6,fr7,fr229,fr42,fr75,fr61,fr58,fr62,fr63,fr230],[2,2514872,78234636,7001124,17588992,79679402,20978570,40,19994043012,10009343240,4671620,53006334,3347704,18139399,841386,1328630,2039282,18139399]⟩,⟨[fr228,fr25,fr2,fr3,fr115,fr4,fr26,fr5,fr6,fr7,fr229,fr37,fr75,fr30,fr236,fr79,fr80,fr81,fr54],[20,782346360,41782868,184351704,217672788,724236424,282343296,400,199940430120,100093432400,46716200,25148720,178592232,8067603,8413860,5218697,264981676,20392820,54418197]⟩,⟨[fr228,fr25,fr4,fr26,fr5,fr188,fr6,fr7,fr66,fr229,fr37,fr75,fr82,fr236,fr79,fr80,fr81,fr230],[1,29873466,39839701,10489285,20,6147529,10000117829,5004671620,3096323,2335810,1257436,1673852,2646967,420693,664315,3978965,1019641,3124290]⟩]
private theorem frk15:FQ.allOk 18 frc15=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem upperP640x66:Rules53 .p 64 ⟨31351801,15676026,-24569925,5890677,6394885,-12284962,-4225125,0,749309,9190608,0,5000000000,-2774238,20,59686,290323,277429⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi un ut ezr erz kz z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi un ut ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so un ut ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 0 ζ h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.so h.cz un ut uv cm ie gr her z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 1 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv cm ie gr her z0x1 z0x2
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 2 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x0 z0x1 z0x2 d0x0
   ·rcases step53 r (65) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut av cm hg z0x0 z0x1 z0x2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 4 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.cz un ut ue hs g0x0 wax0 wax1 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 5 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 3 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hs hL hX xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 5 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hk rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 6 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv hg ie la high.eq wax0 wax1
   ·rcases step53 w (76) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut uv av hg high.eq wax0 wax1 wax2 wax3 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz un ut yn ya hg la high.eq wax0 wax1 wax2 wax3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut g0x0 wax0 wax1 wax2 wax3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 high.eq g0x0 wax0 d0x0 d1x1 d1x3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut yn ya hg la high.eq wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d1x5
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 10 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz un ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz uv high.w2 high.w5 g0x0 wax0 wax1 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 k (69) with d3x0|d3x0
        ·rcases step53 w (85) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.ha hg high.eq wax0 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 12 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 d0x1 d0x2 d1x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax1 eq7 d0x2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 d0x1 d0x2 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d1x1 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d1x0 d1x1 d1x5 d2x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut yn ya high.eq g0x0 wax1 eq7 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ay ie lm high.eq d0x1 d2x0
       ·rcases step53 p (1031) with d3x0|d3x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d0x3 d2x0 d3x0 d4x0
         ·rcases step53 r (44) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 d1x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut high.w5 g0x0 wax0 wax1 d1x0 d5x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.1 ya hg high.eq d0x1 d2x0 d4x0
         ·rcases step53 r (44) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 d1x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut high.w5 g0x0 wax0 wax1 d1x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 ie high.w2 d0x1 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ay ie lm high.eq d0x1 d2x0
       ·rcases step53 p (1031) with d3x0|d3x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d0x3 d2x0 d3x0 d4x0
         ·rcases step53 r (44) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 d1x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut high.w5 g0x0 wax0 wax1 d1x0 d5x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.1 ya hg high.eq d0x1 d2x0 d4x0
         ·rcases step53 r (44) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 d1x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut high.w5 g0x0 wax0 wax1 d1x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 ie high.w2 d0x1 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 17 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 18 ζ h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 19 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie la high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 20 ζ h.q.hi h.bi h.so h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y d0x1 d0x2 d1x0
    ·rcases splitGap53 h.q.hp (by decide) (64) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 21 ζ h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm high.eq high.w2 g0x1 y
theorem capP64volumex65:Rules53 .p 64 ⟨80652459,30323473,-47251074,19304718,19813251,-39117368,-12163137,2335810,1257436,50,0,5000000000,-9775631,20,420693,664315,1019641⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 23 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz un yn ez ezr erz z0x0 z0x1 z0x2 z0x3 d0x0
   ·rcases step53 r (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 24 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pole.1 re ut yn ezr z0x0 z0x1 z0x2 z0x3 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 25 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut yn ez erz z0x0 z0x1 z0x2 z0x3 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 27 ζ h.q.hc h.q.hv.1 h.bi h.so un yn ez ezr erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x0
   ·rcases step53 r (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 28 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 re ut yn ezr z0x0 z0x1 z0x2 z0x3 z0x4 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 29 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.pay.pole.1 ut yn ez erz z0x0 z0x1 z0x2 z0x3 z0x4 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re un ut yn ez erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi re un ut yn ez erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re un ut yn ez erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz un ut yn ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi un ut yn ez kz kwz z0x0 z0x1 z0x2
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases splitMultiple53 hb0 (by decide) (-3) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz un ut yn ez kwz z0x1 d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz av uk ay ez az z0x1 d0x0 d1x0 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pole.1 ut yn z0x1 d0x0 d1x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 d2x1 d3x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pole.1 yn kz z0x0 z0x1 d0x0 d4x0 d4x5 ve
      ·rcases step53 w (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut kwz z0x1 d0x0 d1x0 d3x0 d4x0 d5x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 ya d3x0 d5x1
       ·rcases step53 k (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 d2x1 d2x2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv yn cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn cm hg z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn cm hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 11 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn cm hg z0x0 z0x1 z0x2 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases step53 k (32) with d3x0|d3x0
      ·rcases step53 b (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 12 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.cz un ut yn ef her z0x0 z0x1 z0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 13 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz un ut yn her hw z0x0 z0x1 z0x2 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn her z0x0 z0x1 z0x2 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 15 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 16 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 17 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
    ·rcases step53 r (65) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 hg z0x0 d0x0 d1x1 d1x3 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (32) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn z0x0 z0x1 z0x2 d1x0 d1x5 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 19 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 20 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 21 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv yn cm ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn hg hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 23 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz re un ut yn hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 k (0) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 3 h.q.hv.1 h.b0 h.so d1x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 24 ζ h.q.hc h.q.he.2 h.so h.cz re un ut yn hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 25 ζ h.q.hc h.q.he.2 h.q.hi h.cz un ut yn hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
      ·rcases step53 w (1) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 26 ζ h.q.hc h.bi h.cz re un ut yn ie hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 27 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn hk g0x0 wax0 wax1 wax2 d3x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 28 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 6 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn cm hk hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 7 ζ h.q.he.2 h.bi h.so h.cz re un ut ue yn cm hk rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.cz un ut yn hg la high.eq wax0 wax1
   ·rcases splitGap53 h.q.hp (by decide) (25) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 30 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut yn hg la high.eq wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 31 ζ h.q.hc h.q.he.2 h.b0 h.bi h.so h.cz un ut uv ay high.eq g0x0 wax0 wax1 wax2 wax3 d0x0
   ·rcases step53 w (83) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.bi h.cz un ut yn hg la high.eq wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz un ut yn ie g0x0 wax0 wax1 wax2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn ay lm high.eq high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz uv av ay lm high.eq high.w2 g0x0 wax0 wax1 d0x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 a (0) with d3x0|d3x0
        ·rcases step53 k (69) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 4 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut yn lm high.eq g0x0 wax0 wax1 d1x0 d2x0 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut yn high.eq g0x0 wax1 eq7 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 wax1 d0x1 d0x2 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 wax0 wax1 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 b (0) with d2x0|d2x0
       ·rcases step53 k (69) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pole.1 ut yn high.eq g0x0 wax1 eq7 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 0 h.q.he.2 h.bi d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ay ie lm high.eq d0x1 d1x0
      ·rcases step53 k (68) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 9 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax1 eq7 d0x1 d0x2 d1x0 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ay ie lm high.eq d0x1 d1x0
      ·rcases step53 k (68) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 9 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax1 eq7 d0x1 d0x2 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn ay lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut yn la high.eq g0x0 g0x1 y d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 12 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut yn la high.eq g0x0 g0x1 y d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut yn lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x0
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 15 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.cz un ut yn la high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 18 ζ h.q.he.2 h.bi h.so h.cz av yn lm la high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0
      ·rcases step53 r (128) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 19 ζ h.q.hv.1 h.bi h.cz h.pay.pole.1 ut yn ie high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 20 ζ h.q.he.2 h.bi h.cz h.pay.pole.1 ut yn ay high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x2 d4x0
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d2x1 d4x0
       ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x0 d5x0
        ·rcases step53 w (256) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 21 ζ h.q.hi h.cz h.pay.pole.1 ut yn high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x2 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d2x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 22 ζ h.q.hi h.cz h.pay.pole.1 ut ay high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x1 d3x0 d5x1 d5x2
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d5x1 d6x0
         ·rcases step53 k (128) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 23 ζ h.q.he.2 h.q.hv.1 h.so h.cz h.pay.pole.1 ut lm g0x0 g0x1 y d0x0 d0x1 d0x2 d3x0 d5x1 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 24 ζ h.q.he.2 h.q.hi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d3x0 d5x1 d6x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 1 h.q.he.2 h.bi d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 25 ζ h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut ay ie lm high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 25 ζ h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut ay ie lm high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 26 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 27 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn ay lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut yn lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
