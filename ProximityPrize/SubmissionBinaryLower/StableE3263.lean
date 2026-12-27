import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 157439337 (.sub (.v 0) (.v 1))) (.mul 28708200 (.v 1))) (.mul (-185136344) (.v 2))) (.mul 60427665 (.v 3))) (.mul 39249377 (.sub (.v 4) (.v 5)))) (.mul (-99676442) (.v 6))) (.mul (-56097491) (.sub (.v 7) (.v 5)))) (.mul 9602809 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 12518540 (.v 11))) (.mul 150000500 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr5:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr7:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr11:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr15:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr16:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr17:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr18:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr21:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr22:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr23:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr24:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr25:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def fr26:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr27:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr28:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr29:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr30:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr31:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr32:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr33:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr34:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr35:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fr36:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr37:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr38:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr39:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def fr40:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def fr41:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def fr42:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr43:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr44:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr45:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr46:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr47:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr48:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr49:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr50:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr51:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr52:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr53:FQ.R:=.le (.k 32) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr55:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fr56:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 157439337 (.sub (.v 0) (.v 1))) (.mul 28708200 (.v 1))) (.mul (-185136344) (.v 2))) (.mul 60427665 (.v 3))) (.mul 39249377 (.sub (.v 4) (.v 5)))) (.mul (-99676442) (.v 6))) (.mul (-56097491) (.sub (.v 7) (.v 5)))) (.mul 9602809 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 12518540 (.v 11))) (.mul 87817156 (.v 6))) (.mul 150000500 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr57:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr58:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def fr59:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.neg (.k 1)))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr61:FQ.R:=.le (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.mul 6 (.v 0))) (.mul 4 (.v 2))
private noncomputable def fr62:FQ.R:=.le (.v 4) (.v 3)
private noncomputable def fr63:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr64:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr65:FQ.R:=.le (.v 2) (.neg (.k 1))
private noncomputable def fr66:FQ.R:=.le (.mul 32 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr67:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr68:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr69:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr70:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr71:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr72:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 32 (.k 0))
private noncomputable def fr73:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 6)
private noncomputable def fr74:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 0))
private noncomputable def fr75:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 0))
private noncomputable def fr76:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr77:FQ.R:=.le (.v 4) (.add (.v 3) (.v 0))
private noncomputable def fr78:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def fr79:FQ.R:=.le (.mul 32 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fr80:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr81:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr82:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr83:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr84:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def fr85:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 7)
private noncomputable def fr86:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr87:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr88:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr89:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr90:FQ.R:=.le (.mul 32 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr91:FQ.R:=.le (.v 2) (.k 3)
private noncomputable def fr92:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fr93:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1))
private noncomputable def fr94:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr95:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def fr96:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def fr97:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr98:FQ.R:=.le (.sub (.v 12) (.k 32)) (.v 11)
private noncomputable def fr99:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr100:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr101:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr103:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 2))
private noncomputable def fr104:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 12))
private noncomputable def fr105:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr106:FQ.R:=.eq (.v 12) (.k 32)
private noncomputable def fr107:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr108:FQ.R:=.eq (.v 12) (.mul 2 (.k 32))
private noncomputable def fr109:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fr110:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr111:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr112:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr113:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 32 (.k 2))
private noncomputable def fr114:FQ.R:=.eq (.v 7) (.mul 3 (.k 32))
private noncomputable def fr115:FQ.R:=.le (.mul 4 (.k 32)) (.v 7)
private noncomputable def fr116:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr117:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr118:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr119:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr120:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr121:FQ.R:=.eq (.v 5) (.mul 3 (.k 32))
private noncomputable def fr122:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 31))
private noncomputable def fr123:FQ.R:=.eq (.v 12) (.mul 3 (.k 32))
private noncomputable def fr124:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def fr125:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr126:FQ.R:=.le (.v 4) (.k 64)
private noncomputable def fr127:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 7))
private noncomputable def fr128:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 4)
private noncomputable def fr129:FQ.R:=.le (.mul 32 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr130:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr131:FQ.R:=.le (.v 3) (.k 63)
private noncomputable def fr132:FQ.R:=.le (.add (.k 63) (.k 1)) (.v 3)
private noncomputable def fr133:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr134:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def fr135:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def fr136:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr137:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 10))
private noncomputable def fr138:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def fr139:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr140:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr141:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr142:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def fr143:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr144:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def fr145:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr146:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr147:FQ.R:=.le (.v 7) (.k 2)
private noncomputable def fr148:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 32 (.k 2))
private noncomputable def fr149:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr150:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr151:FQ.R:=.le (.v 8) (.k 2)
private noncomputable def fr152:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr153:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def fr154:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr155:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr156:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr157:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def fr158:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr159:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr160:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr161:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr162:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr163:FQ.R:=.le (.k 32) (.v 9)
private noncomputable def fr164:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr165:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 7)) (.v 4))
private noncomputable def fr166:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.k 0)
private noncomputable def fr167:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr168:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr169:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr170:FQ.R:=.eq (.v 6) (.k 32)
private noncomputable def fr171:FQ.R:=.le (.v 2) (.k 21)
private noncomputable def fr172:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr173:FQ.R:=.le (.v 2) (.k 22)
private noncomputable def fr174:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 4)))
private noncomputable def fr175:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def fr176:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr177:FQ.R:=.eq (.v 5) (.k 32)
private noncomputable def fr178:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def fr179:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 0)
private noncomputable def fr180:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 11))
private noncomputable def fr181:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr182:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def fr183:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def fr184:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 1)) (.v 3)) (.k 1)) (.v 2)) (.v 4)) (.k 0)
private noncomputable def fr185:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 0)
private noncomputable def fr186:FQ.R:=.le (.v 1) (.k 23)
private noncomputable def fr187:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 32 (.k 2))
private noncomputable def fr188:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr189:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr190:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 0)
private noncomputable def fr191:FQ.R:=.le (.v 3) (.k 46)
private noncomputable def fr192:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 1)
private noncomputable def fr193:FQ.R:=.le (.v 2) (.k 46)
private noncomputable def fr194:FQ.R:=.le (.v 0) (.k 22)
private noncomputable def fr195:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr196:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr197:FQ.R:=.le (.v 7) (.k 46)
private noncomputable def fr198:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr199:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 4)
private noncomputable def fr200:FQ.R:=.le (.v 2) (.k 25)
private noncomputable def fr201:FQ.R:=.le (.add (.k 25) (.k 1)) (.v 0)
private noncomputable def fr202:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 12))
private noncomputable def fr203:FQ.R:=.eq (.v 9) (.k 32)
private noncomputable def fr204:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 6)
private noncomputable def fr205:FQ.R:=.le (.v 3) (.k 22)
private noncomputable def fr206:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr207:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 4))
private noncomputable def fr208:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr209:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr210:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr211:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr212:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr213:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr214:FQ.R:=.le (.sub (.v 7) (.v 8)) (.v 7)
private noncomputable def fr215:FQ.R:=.eq (.v 9) (.mul 3 (.k 32))
private noncomputable def fr216:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def fr217:FQ.R:=.le (.v 7) (.k 129)
private noncomputable def fr218:FQ.R:=.eq (.v 6) (.mul 3 (.k 32))
private noncomputable def fr219:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 4)
private noncomputable def fr220:FQ.R:=.le (.v 2) (.k 65)
private noncomputable def fr221:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 4)
private noncomputable def fr222:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 319817940 (.sub (.v 0) (.v 1))) (.mul 159896971 (.v 1))) (.mul (-247709093) (.v 2))) (.mul 65171688 (.v 3))) (.mul 58683459 (.sub (.v 4) (.v 5)))) (.mul (-20439507) (.v 6))) (.mul (-70872284) (.sub (.v 7) (.v 5)))) (.mul 10614011 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17503286 (.v 11))) (.mul 150000500 (.v 10))) (.k 0)
private noncomputable def fr223:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 319817940 (.sub (.v 0) (.v 1))) (.mul 159896971 (.v 1))) (.mul (-247709093) (.v 2))) (.mul 65171688 (.v 3))) (.mul 58683459 (.sub (.v 4) (.v 5)))) (.mul (-20439507) (.v 6))) (.mul (-70872284) (.sub (.v 7) (.v 5)))) (.mul 10614011 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17503286 (.v 11))) (.mul 50 (.v 6))) (.mul 150000500 (.v 10))) (.mul 257874 (.v 12))) (.k 0)
private noncomputable def fr224:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr225:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr226:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 32 (.k 0))
private noncomputable def fr227:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def fr228:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 2))
private noncomputable def fr229:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr230:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr231:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def fr232:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr233:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr234:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr235:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr236:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr237:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr238:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def fr239:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 1)) (.v 3)) (.v 2)) (.v 4))
private noncomputable def fr240:FQ.R:=.le (.v 0) (.k 21)
private noncomputable def fr241:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3)))
private noncomputable def fr242:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fr243:FQ.R:=.le (.v 7) (.k 43)
private noncomputable def fr244:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 7)
private noncomputable def fr245:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr246:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr247:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 0))
private noncomputable def fr248:FQ.R:=.le (.v 3) (.k 26)
private noncomputable def fr249:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr250:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def fr251:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 32))
private noncomputable def fr252:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr26,fr27,fr28],[1,1,1]⟩,⟨[fr189,fr190,fr180],[1,1,1]⟩,⟨[fr189,fr201,fr202],[1,1,1]⟩,⟨[fr210,fr211,fr212],[1,1,1]⟩,⟨[fr233,fr234,fr235],[1,2,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr192,fr193,fr194,fr195],[2,2,2,1]⟩,⟨[fr19,fr27,fr245,fr44],[2,1,1,3]⟩]
private theorem frk1:FQ.allOk 3 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr82,fr3,fr154,fr44,fr70],[3,2,1,1,2]⟩,⟨[fr37,fr225,fr226,fr22,fr41],[2,1,1,3,2]⟩]
private theorem frk2:FQ.allOk 4 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr37,fr38,fr39,fr40,fr41],[1,2,2,1,1]⟩,⟨[fr60,fr76,fr77,fr78,fr79],[2,2,2,2,1]⟩,⟨[fr76,fr77,fr78,fr86,fr79],[2,2,2,(-2),1]⟩,⟨[fr76,fr77,fr91,fr86,fr79],[2,2,2,(-2),1]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr60,fr61,fr62,fr63,fr64,fr65,fr66],[12,2,12,12,10,22,7]⟩,⟨[fr82,fr60,fr76,fr13,fr120,fr121,fr122],[5,3,3,3,1,(-4),6]⟩,⟨[fr82,fr13,fr135,fr120,fr136,fr27,fr137],[19,6,8,2,3,3,12]⟩,⟨[fr82,fr19,fr155,fr140,fr86,fr156],[2,1,1,1,(-3),1]⟩,⟨[fr174,fr175,fr176,fr177,fr178,fr179,fr180],[2,1,1,2,2,4,1]⟩,⟨[fr60,fr174,fr175,fr176,fr177,fr178,fr181],[4,2,1,1,2,2,3]⟩,⟨[fr158,fr155,fr161,fr86,fr156],[1,1,1,(-5),1]⟩,⟨[fr2,fr135,fr183,fr184,fr185,fr186,fr187],[1,2,(-1),1,2,1,1]⟩,⟨[fr2,fr135,fr183,fr184,fr185,fr191,fr187],[2,4,(-2),2,2,2,1]⟩,⟨[fr2,fr135,fr183,fr184,fr191,fr179,fr187],[2,4,(-2),2,2,2,1]⟩,⟨[fr60,fr76,fr158,fr198,fr177,fr199,fr200],[5,3,2,1,4,5,4]⟩,⟨[fr183,fr238,fr177,fr239,fr240,fr241],[1,1,2,1,2,1]⟩,⟨[fr60,fr174,fr175,fr246,fr177,fr176,fr247],[4,2,1,3,2,1,2]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr64,fr2,fr29,fr60,fr71,fr72,fr73,fr74],[2,7,3,1,1,1,3,2]⟩,⟨[fr60,fr76,fr157,fr158,fr159,fr160,fr161,fr137],[6,4,2,2,2,3,3,3]⟩,⟨[fr60,fr76,fr63,fr168,fr169,fr170,fr171,fr172],[10,4,6,2,2,8,10,5]⟩,⟨[fr60,fr157,fr158,fr159,fr160,fr161,fr141,fr173],[6,2,6,2,3,3,1,4]⟩,⟨[fr60,fr76,fr63,fr168,fr170,fr173,fr208,fr172],[10,4,6,2,8,10,2,5]⟩,⟨[fr60,fr76,fr158,fr159,fr160,fr218,fr219,fr220],[3,2,1,1,3,2,3,3]⟩,⟨[fr82,fr76,fr160,fr155,fr86,fr156,fr218,fr251],[3,1,(-1),1,(-5),(-1),(-2),3]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr2,fr29,fr12,fr60,fr110,fr111,fr112,fr113,fr114],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[fr2,fr29,fr12,fr60,fr110,fr111,fr112,fr113,fr115],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[fr19,fr138,fr139,fr136,fr140,fr27,fr141,fr142,fr143],[8,6,3,1,3,4,9,6,6]⟩,⟨[fr60,fr138,fr158,fr213,fr139,fr161,fr143],[3,1,3,1,2,2,1]⟩,⟨[fr19,fr138,fr139,fr27,fr141,fr142,fr136,fr140,fr143],[8,6,3,4,9,6,1,3,6]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr64,fr19,fr2,fr60,fr71,fr144,fr145,fr146,fr147,fr148],[10,1,7,3,3,8,(-4),5,1,3]⟩,⟨[fr2,fr29,fr60,fr71,fr144,fr164,fr145,fr166,fr182,fr148],[14,4,2,2,4,2,(-2),2,2,1]⟩,⟨[fr2,fr29,fr60,fr71,fr144,fr164,fr145,fr166,fr205,fr148],[14,4,2,2,4,2,(-2),2,2,1]⟩,⟨[fr64,fr2,fr29,fr230,fr60,fr71,fr144,fr145,fr231,fr148],[5,7,3,3,1,1,6,(-3),5,1]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr2,fr29,fr60,fr71,fr162,fr163,fr164,fr165,fr166,fr167,fr148],[21,4,3,3,1,8,5,(-4),5,1,3]⟩,⟨[fr2,fr60,fr71,fr162,fr164,fr165,fr203,fr204,fr205,fr206,fr207],[7,1,1,3,3,3,6,4,2,3,3]⟩,⟨[fr2,fr29,fr60,fr71,fr214,fr164,fr165,fr166,fr215,fr216,fr131],[21,8,3,3,1,1,(-2),1,(-4),1,6]⟩]
private theorem frk8:FQ.allOk 10 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11],[3,37555620,150812616,298375855,87817556,33736958,28808427,175633312,3536256,86122800,(-5647883),507618354]⟩,⟨[fr0,fr1,fr12,fr2,fr13,fr4,fr14,fr15,fr16,fr7,fr10,fr17,fr18],[1,12518540,129077632,558542278,131088641,128731137,168027366,1178752,9602809,228754074,(-91839264),9602809,279271064]⟩,⟨[fr0,fr1,fr19,fr3,fr14,fr5,fr20,fr6,fr8,fr10,fr21,fr22],[1,12518540,28708200,128731137,169206118,7108270,182778840,9602809,92568172,56097491,116524556,116525156]⟩,⟨[fr0,fr1,fr23,fr3,fr14,fr20,fr16,fr8,fr9,fr10,fr17,fr24,fr25],[1,12518540,7108270,128731137,169206118,125362440,87816956,63859972,28708200,(-148244621),87816956,94925826,78214147]⟩,⟨[fr0,fr1,fr2,fr29,fr3,fr4,fr14,fr15,fr16,fr10,fr17,fr30,fr31],[3,37555620,450,127720094,279271064,106922347,504082098,3536256,28808427,3753272,28808427,185034467,113994859]⟩,⟨[fr0,fr1,fr2,fr3,fr14,fr15,fr16,fr7,fr9,fr10,fr17,fr32,fr33],[1,12518540,110458753,128731137,168027366,1178752,8424057,79392899,108101099,(-68851722),8424057,1178752,87817556]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr14,fr15,fr16,fr7,fr10,fr34,fr35,fr36],[1,12518540,171309382,64538816,64192321,168027366,1178752,9602809,99676442,105799202,123496841,66549825,85654616]⟩,⟨[fr0,fr1,fr3,fr14,fr15,fr16,fr42,fr10,fr35,fr43,fr44,fr31,fr45],[3,37555620,386193411,504082098,3536256,218695012,43062300,(-93464839),87816356,87818156,555409032,299029326,189886585]⟩,⟨[fr0,fr1,fr23,fr2,fr3,fr4,fr14,fr15,fr7,fr9,fr43,fr46],[1,12518540,16189660,4992271,111883023,16848114,168027366,1178752,44237405,39249377,26731437,9602809]⟩,⟨[fr0,fr1,fr29,fr3,fr14,fr6,fr47,fr48,fr49,fr50,fr51,fr52],[1,12518540,31719465,128731137,169206118,9602809,60427665,32561549,2357504,99676442,39249377,56097491]⟩,⟨[fr0,fr1,fr12,fr2,fr29,fr3,fr20,fr15,fr6,fr16,fr9,fr42,fr53],[2,25037080,1200,204069392,175633912,257462274,672109464,338412236,2357504,16848114,199354084,16848114,60427665]⟩,⟨[fr0,fr1,fr23,fr2,fr3,fr4,fr20,fr15,fr6,fr7,fr54,fr55],[6,75111240,172245600,247196236,539336510,233050312,2016328392,1015236708,57616854,425813052,131961628,117748131]⟩,⟨[fr222,fr1,fr12,fr19,fr3,fr4,fr20,fr15,fr6,fr8,fr9,fr67],[2,35006572,76486703,112877686,254670250,65171688,748423770,342457044,21228022,40794038,76571679,1201]⟩]
private theorem frk9:FQ.allOk 12 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr56,fr1,fr23,fr29,fr57,fr3,fr4,fr20,fr15,fr6,fr58,fr44,fr59],[2,25037080,23718572,141937684,131961628,223766046,33696228,672109464,338412236,19205618,100,93550092,39249377]⟩,⟨[fr56,fr1,fr19,fr4,fr5,fr20,fr15,fr6,fr58,fr67,fr44,fr22,fr27],[1,12518540,43927046,28707400,11859286,336054732,169206118,9602809,50,27390091,70306744,3012865,100023737]⟩,⟨[fr56,fr1,fr3,fr5,fr20,fr15,fr6,fr58,fr68,fr44,fr69,fr22,fr70],[1,12518540,184829428,39249377,336054732,169206118,9602809,50,27390091,157746253,56097491,60427665,56098291]⟩,⟨[fr56,fr1,fr2,fr29,fr3,fr4,fr20,fr15,fr6,fr58,fr68,fr75,fr31],[6,75111240,115234608,233045512,539336510,233050312,2016328392,1015236708,57616854,300,60805912,51767317,131961628]⟩,⟨[fr56,fr1,fr23,fr19,fr3,fr14,fr6,fr58,fr48,fr80,fr81,fr49,fr82],[1,12518540,11859286,28708200,128731137,169206118,9602809,50,185136344,39249377,56097491,2357504,51767317]⟩,⟨[fr56,fr1,fr23,fr19,fr3,fr14,fr6,fr58,fr48,fr80,fr49,fr83,fr84],[1,12518540,11859286,28708200,128731137,169206118,9602809,50,185136344,39249377,2357504,56097491,60427665]⟩,⟨[fr56,fr1,fr23,fr29,fr3,fr4,fr14,fr6,fr58,fr48,fr49,fr75,fr85],[2,25037080,23718572,141937684,157785232,99677042,338412236,19205618,100,(-170373164),4715008,39249377,65980814]⟩,⟨[fr56,fr1,fr23,fr19,fr3,fr20,fr15,fr87,fr6,fr58,fr88,fr89,fr75],[2,25037080,57414800,57416400,257462274,1042382152,338412236,370272688,19205618,100,233050312,33696228,56097491]⟩,⟨[fr56,fr1,fr23,fr29,fr3,fr20,fr15,fr87,fr6,fr58,fr67,fr89,fr90],[2,25037080,57414800,175633912,257462274,866748240,338412236,194638776,19205618,100,233050312,33696228,60427665]⟩,⟨[fr56,fr1,fr23,fr29,fr3,fr4,fr20,fr15,fr6,fr58,fr67,fr88,fr44],[1,12518540,11859286,44237405,111883023,16848114,336054732,169206118,9602809,50,39249377,26731437,73506483]⟩,⟨[fr56,fr1,fr23,fr19,fr3,fr14,fr6,fr58,fr88,fr48,fr81,fr49,fr75],[2,25037080,23718572,57416400,257462274,338412236,19205618,100,131961628,370272688,33696228,4715008,39249377]⟩,⟨[fr56,fr1,fr23,fr19,fr3,fr20,fr15,fr87,fr6,fr58,fr92,fr93,fr75],[2,25037080,57414800,57416400,257462274,1042382152,338412236,370272688,19205618,100,233050312,33696228,56097491]⟩,⟨[fr56,fr1,fr23,fr29,fr3,fr20,fr15,fr87,fr6,fr58,fr67,fr93,fr90],[2,25037080,57414800,175633912,257462274,866748240,338412236,194638776,19205618,100,233050312,33696228,60427665]⟩,⟨[fr56,fr1,fr23,fr29,fr3,fr4,fr20,fr15,fr6,fr58,fr67,fr92,fr44],[1,12518540,11859286,44237405,111883023,16848114,336054732,169206118,9602809,50,39249377,26731437,73506483]⟩,⟨[fr56,fr1,fr19,fr3,fr14,fr6,fr58,fr68,fr94,fr95,fr48,fr81,fr49],[1,12518540,56098291,128731137,169206118,9602809,50,27390091,39249377,51767317,157746253,56097491,2357504]⟩,⟨[fr56,fr1,fr23,fr29,fr3,fr4,fr20,fr15,fr87,fr6,fr58,fr67,fr96],[1,12518540,11859286,44237405,111883023,16848114,409561215,169206118,73506483,9602809,50,39249377,26731437]⟩,⟨[fr56,fr2,fr29,fr3,fr4,fr97,fr16,fr98,fr58,fr68,fr99,fr100,fr101,fr11],[12,9489641,597479151,996209651,176567987,9430016,115233708,150222480,50079560,173952642,130266071,185998003,310603902,2030473416]⟩,⟨[fr56,fr23,fr2,fr29,fr102,fr14,fr15,fr6,fr98,fr58,fr100,fr101,fr103,fr104],[2,106238724,344697734,200045874,24411962,336054732,2357504,19205618,25037080,331323378,128731137,(-153143099),68303472,211251289]⟩,⟨[fr56,fr1,fr2,fr29,fr3,fr4,fr14,fr15,fr16,fr68,fr101,fr103,fr105,fr106],[6,75111240,900,98606186,558542128,213844694,1008164196,7072512,57616854,156834002,57616854,32561699,227989718,115233408]⟩,⟨[fr56,fr2,fr29,fr4,fr14,fr15,fr6,fr68,fr100,fr107,fr101,fr103,fr108,fr109],[2,669552464,257460674,108284910,336054732,2357504,19205618,50870110,74588682,240981782,(-74588682),122445927,(-174214544),(-25037080)]⟩,⟨[fr56,fr1,fr29,fr3,fr14,fr15,fr6,fr68,fr101,fr116,fr117,fr118,fr119,fr106],[18,225333720,539154752,2317160466,3024492588,21217536,172850562,350627184,800239620,496973568,345461636,454777984,543848985,1600478340]⟩,⟨[fr56,fr29,fr3,fr4,fr14,fr15,fr6,fr68,fr100,fr101,fr117,fr118,fr108,fr109],[6,221385288,485873636,76052804,1008164196,7072512,57616854,99177698,105230191,25035880,65142973,65123098,(-25039780),(-75111240)]⟩,⟨[fr56,fr2,fr3,fr14,fr15,fr6,fr68,fr99,fr100,fr116,fr123,fr124,fr125,fr126],[6,762423456,409820832,1008164196,7072512,57616854,526901736,60427665,181282995,155301951,(-291785120),25037080,356346792,794020422]⟩,⟨[fr56,fr2,fr29,fr3,fr4,fr14,fr15,fr6,fr68,fr100,fr101,fr123,fr124,fr127],[30,1367942808,1693074072,2168836038,901328304,5040820980,35362560,288084270,40106304,395884884,(-395884884),(-1042142068),125185400,390798213]⟩,⟨[fr56,fr23,fr19,fr3,fr14,fr15,fr16,fr101,fr123,fr124,fr44,fr25,fr128,fr129],[6,71155716,172249200,772386822,1008164196,7072512,699150936,699150936,1348227412,25037080,1110818064,641534082,1297213188,181282995]⟩,⟨[fr56,fr23,fr2,fr29,fr3,fr4,fr14,fr15,fr130,fr101,fr123,fr124,fr32,fr131],[3,35577858,1074709992,485956608,100152807,286040604,504082098,3536256,117748131,(-117748131),(-260533492),12518540,146556558,390798213]⟩,⟨[fr56,fr3,fr14,fr15,fr130,fr101,fr117,fr118,fr123,fr124,fr125,fr44,fr32,fr132],[6,772386822,1008164196,7072512,43064700,146760123,103700223,86124600,243445786,25037080,2606739,1024693464,100681554,362565990]⟩,⟨[fr56,fr23,fr29,fr3,fr4,fr14,fr6,fr101,fr116,fr123,fr124,fr48,fr133,fr49],[6,71155716,320582861,591103827,181282995,1015236708,57616854,25035880,130266071,(-2700),25037080,(-455961061),25035880,14145024]⟩,⟨[fr56,fr2,fr29,fr3,fr4,fr14,fr15,fr6,fr98,fr68,fr100,fr101,fr118,fr134],[6,195428919,156242315,485873636,76052804,1008164196,7072512,57616854,50071460,294606617,105230191,25035880,130266071,25039780]⟩,⟨[fr56,fr1,fr19,fr14,fr15,fr101,fr149,fr44,fr27,fr150,fr106,fr151,fr32,fr119],[2,25037080,587335890,336054732,2357504,233050312,136228608,506501296,257462274,432404396,466100524,233050312,19205618,60427665]⟩,⟨[fr56,fr1,fr23,fr19,fr2,fr4,fr14,fr15,fr16,fr58,fr101,fr152,fr27,fr103],[2,25037080,479698008,101033980,294836434,223274710,336054732,2357504,19205618,417568300,(-208784100),227989718,34187564,162847045]⟩,⟨[fr56,fr1,fr19,fr14,fr15,fr16,fr99,fr101,fr149,fr44,fr27,fr106,fr153,fr119],[18,225333720,1178181248,3024492588,21217536,172850562,648606594,2097452808,145046482,3477500674,2317160466,1600478340,21217536,543848985]⟩]
private theorem frk10:FQ.allOk 13 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr56,fr19,fr4,fr14,fr15,fr6,fr99,fr100,fr101,fr149,fr44,fr27,fr108,fr109],[36,1128042550,847115037,6048985176,42435072,345701124,390798213,240582933,931811706,68148950,2382265454,3306040029,(-150238680),(-450667440)]⟩,⟨[fr56,fr19,fr4,fr14,fr15,fr6,fr99,fr100,fr101,fr149,fr44,fr27,fr123,fr124],[36,1128042550,847115037,6048985176,42435072,345701124,390798213,240582933,931811706,68148950,2382265454,3306040029,(-16200),150222480]⟩,⟨[fr56,fr19,fr4,fr14,fr15,fr6,fr98,fr99,fr100,fr101,fr149,fr44,fr27,fr134],[36,1128042550,847115037,6048985176,42435072,345701124,300428760,390798213,240582933,931811706,68148950,2382265454,3306040029,150238680]⟩,⟨[fr56,fr1,fr29,fr3,fr14,fr15,fr130,fr68,fr99,fr188,fr106,fr46,fr44,fr119],[30,375556200,1656554560,3861934110,5040820980,35362560,96853758,1074807878,32284586,699150936,2667463900,384938028,2822727882,906414975]⟩,⟨[fr56,fr1,fr3,fr14,fr15,fr16,fr68,fr101,fr188,fr106,fr44,fr196,fr197,fr119],[2,25037080,257462274,336054732,2357504,19205618,122767550,19205618,36036790,182558296,247505138,74412542,33660744,60427665]⟩,⟨[fr56,fr1,fr2,fr29,fr4,fr14,fr15,fr16,fr58,fr68,fr107,fr101,fr209,fr103],[2,25037080,1117084556,219049438,257462274,336054732,2357504,19205618,485943428,238458710,34187564,(-242971664),262177282,197034609]⟩,⟨[fr56,fr1,fr29,fr3,fr14,fr15,fr16,fr68,fr101,fr188,fr106,fr44,fr105,fr119],[10,125185400,235625208,1287311370,1680273660,11787520,96028090,546516262,96028090,213844694,1047434456,1069221970,237419734,302138325]⟩,⟨[fr56,fr2,fr29,fr3,fr4,fr14,fr15,fr16,fr68,fr99,fr101,fr209,fr108,fr109],[6,293171841,391738577,591103827,181282995,1008164196,7072512,57616854,287119348,162847045,350729970,195428019,(-25039780),(-75111240)]⟩,⟨[fr56,fr3,fr4,fr14,fr15,fr130,fr68,fr101,fr209,fr123,fr124,fr32,fr44,fr217],[6,591103827,181282995,1008164196,7072512,496968768,190316790,(-758441274),261472506,(-1566957008),25037080,554585622,195369294,1175215731]⟩,⟨[fr56,fr23,fr29,fr3,fr4,fr14,fr15,fr16,fr101,fr188,fr123,fr124,fr44,fr221],[30,160408386,1440009435,2955519135,906414975,5040820980,35362560,288084270,288084270,97685097,716536628,125185400,488420985,1074825192]⟩,⟨[fr56,fr2,fr29,fr3,fr4,fr14,fr15,fr16,fr98,fr68,fr99,fr101,fr209,fr134],[6,293171841,391738577,591103827,181282995,1008164196,7072512,57616854,50071460,287119348,162847045,350729970,195428019,25039780]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr4,fr20,fr15,fr224,fr6,fr58,fr67,fr44],[1,17503286,42438,36041824,127335125,32585844,353814866,171228522,20397019,10614011,257874,38286440,117365717]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr14,fr6,fr58,fr48,fr80,fr81,fr49,fr82],[1,17503286,20439457,159896971,159920969,171228522,10614011,257874,247709093,58683459,70872284,9039197,76572880]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr14,fr6,fr58,fr48,fr80,fr49,fr83,fr84],[1,17503286,20439457,159896971,159920969,171228522,10614011,257874,247709093,58683459,9039197,70872284,65171688]⟩,⟨[fr223,fr1,fr19,fr3,fr4,fr14,fr6,fr58,fr68,fr227,fr48,fr49,fr31],[1,17503286,56396405,89048685,70872284,171228522,10614011,257874,38244002,76572880,(-74024045),9039197,58683459]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr20,fr15,fr87,fr6,fr58,fr88,fr89,fr75],[1,17503286,32628282,159896971,159920969,581126940,171228522,247709093,10614011,257874,136043972,12188825,35436142]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr20,fr15,fr87,fr6,fr58,fr67,fr89,fr90],[1,17503286,32628282,23852999,159920969,581126940,171228522,247709093,10614011,257874,136043972,12188825,32585844]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr4,fr20,fr15,fr6,fr58,fr67,fr88,fr44],[1,17503286,20439457,76835862,147732144,12188825,333417847,171228522,10614011,257874,58683459,40794038,198953793]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr14,fr6,fr58,fr88,fr48,fr81,fr49,fr75],[2,35006572,40878914,319793942,319841938,342457044,21228022,515748,198954994,495418186,24377650,18078394,58683459]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr20,fr15,fr87,fr6,fr58,fr92,fr93,fr75],[1,17503286,32628282,159896971,159920969,581126940,171228522,247709093,10614011,257874,136043972,12188825,35436142]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr20,fr15,fr87,fr6,fr58,fr67,fr93,fr90],[1,17503286,32628282,23852999,159920969,581126940,171228522,247709093,10614011,257874,136043972,12188825,32585844]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr4,fr20,fr15,fr6,fr58,fr67,fr92,fr44],[1,17503286,20439457,76835862,147732144,12188825,333417847,171228522,10614011,257874,58683459,40794038,198953793]⟩,⟨[fr223,fr1,fr19,fr3,fr14,fr6,fr58,fr68,fr94,fr95,fr48,fr81,fr49],[1,17503286,198140973,159920969,171228522,10614011,257874,38244002,58683459,76572880,209465091,70872284,9039197]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr20,fr15,fr87,fr6,fr58,fr67,fr96,fr228],[1,17503286,32628282,89024687,159920969,581126940,171228522,247709093,10614011,257874,70872284,65171688,12188825]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr4,fr20,fr15,fr87,fr6,fr58,fr67,fr229],[1,17503286,42438,56438843,127335125,32585844,450783564,171228522,117365717,10614011,257874,38286440,20397019]⟩,⟨[fr223,fr23,fr2,fr102,fr3,fr20,fr15,fr6,fr98,fr58,fr99,fr116,fr232,fr119],[3,625281757,889400385,71558997,479762907,1000253541,513685566,31842033,52509858,148695476,23852999,408131916,587816385,97757532]⟩,⟨[fr223,fr1,fr12,fr19,fr3,fr4,fr20,fr16,fr99,fr101,fr44,fr150,fr106,fr236],[1,17503286,30409727,67052854,127335125,32585844,333417847,10614011,9224143,38286440,117365717,41625041,39418434,171228522]⟩,⟨[fr223,fr1,fr19,fr3,fr4,fr64,fr16,fr99,fr101,fr188,fr44,fr106,fr11,fr237],[3,52509858,125887579,382005375,97757532,27117591,31842033,9984685,(-13474895),25666843,352097151,35005220,513685566,75270983]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr4,fr14,fr15,fr6,fr58,fr100,fr101,fr44,fr103],[10,175032860,5439576,559373234,880456458,320843244,1667089235,45195985,106140110,400488728,198954994,(-198954994),397897978,193939798]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr14,fr15,fr6,fr16,fr101,fr44,fr106,fr242,fr103],[4,70013144,81757828,639587884,639683876,666835694,18078394,18078394,24377650,24377650,990836372,47723804,519798238,129555743]⟩,⟨[fr223,fr1,fr12,fr19,fr3,fr14,fr15,fr16,fr101,fr44,fr150,fr106,fr25,fr119],[2,35006572,478919324,319793942,319841938,333417847,9039197,272087944,272087944,495418186,519798238,543660140,250859922,65171688]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr14,fr15,fr16,fr101,fr44,fr106,fr242,fr32,fr103],[4,70013144,81757828,639587884,639683876,666835694,18078394,24377650,24377650,990836372,47723804,519798238,18078394,129555743]⟩]
private theorem frk11:FQ.allOk 13 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr223,fr1,fr23,fr19,fr3,fr14,fr15,fr130,fr58,fr101,fr44,fr32,fr243,fr119],[2,35006572,40878914,319793942,319841938,333417847,9039197,247710294,495936336,(-247710294),495418186,268938316,519798238,65171688]⟩,⟨[fr223,fr1,fr23,fr19,fr2,fr3,fr4,fr14,fr15,fr16,fr101,fr106,fr244,fr103],[2,35006572,40878914,50855626,42458446,185372780,134469158,333417847,9039197,21228022,21228022,41940296,152547552,69297470]⟩,⟨[fr223,fr1,fr19,fr3,fr14,fr15,fr16,fr101,fr44,fr106,fr117,fr118,fr244,fr119],[2,35006572,113249122,319841938,333417847,9039197,21228022,290166338,392145776,579816928,165665906,103272410,287016710,65171688]⟩,⟨[fr223,fr1,fr19,fr3,fr14,fr15,fr101,fr44,fr150,fr106,fr149,fr151,fr32,fr119],[6,105019716,1917220474,959525814,1000253541,27117591,816263832,1965173882,1559394714,1630980420,478919324,816263832,63684066,195515064]⟩,⟨[fr223,fr1,fr23,fr19,fr2,fr3,fr4,fr14,fr15,fr16,fr58,fr101,fr152,fr103],[2,35006572,651069122,355950730,347553550,32825228,287016710,333417847,9039197,21228022,568249912,(-283867082),305095104,221845022]⟩,⟨[fr223,fr1,fr19,fr3,fr14,fr15,fr16,fr101,fr188,fr44,fr150,fr106,fr119,fr33],[10,175032860,344670100,1599209690,1667089235,45195985,106140110,106140110,250859922,2477090930,341251892,1213141168,325858440,638577166]⟩,⟨[fr223,fr1,fr19,fr3,fr14,fr15,fr16,fr188,fr44,fr150,fr106,fr153,fr119,fr33],[10,175032860,238529990,1599209690,1667089235,45195985,106140110,272087944,2477090930,150199694,1085773036,106140110,325858440,489981012]⟩,⟨[fr223,fr1,fr23,fr2,fr4,fr14,fr15,fr16,fr58,fr68,fr107,fr101,fr209,fr103],[2,35006572,22848516,1103839500,319841938,333417847,9039197,21228022,633900368,319889934,32825228,(-316692310),337920332,254670250]⟩,⟨[fr223,fr1,fr3,fr14,fr15,fr16,fr68,fr99,fr101,fr44,fr150,fr106,fr119,fr248],[4,70013144,639683876,666835694,18078394,42456044,251392382,296993422,933436310,739443990,36156788,677867436,324973587,389260422]⟩,⟨[fr223,fr1,fr3,fr14,fr15,fr130,fr99,fr101,fr44,fr106,fr209,fr32,fr249,fr250],[12,210039432,1919051628,2000507082,54235182,124024250,639587884,1322603405,2972509116,83760786,472135997,251392382,866450397,782060256]⟩,⟨[fr223,fr1,fr12,fr19,fr3,fr14,fr15,fr16,fr101,fr188,fr44,fr106,fr119,fr196],[10,175032860,638577166,344670100,1599209690,1667089235,45195985,106140110,106140110,250859922,2477090930,1213141168,325858440,341251892]⟩,⟨[fr223,fr19,fr102,fr3,fr4,fr20,fr15,fr6,fr99,fr100,fr101,fr44,fr108,fr109],[6,277442001,35524214,738343907,169848221,2000507082,1027371132,63684066,96969899,25666843,229718640,704194302,(-35009276),(-105019716)]⟩,⟨[fr223,fr19,fr102,fr3,fr4,fr20,fr15,fr6,fr99,fr100,fr101,fr44,fr123,fr124],[6,277442001,35524214,738343907,169848221,2000507082,1027371132,63684066,96969899,25666843,229718640,704194302,(-2704),35006572]⟩,⟨[fr223,fr19,fr3,fr4,fr20,fr15,fr6,fr130,fr98,fr99,fr100,fr101,fr44,fr134],[6,277442001,738343907,169848221,2000507082,1027371132,99208280,35524214,70010440,96969899,25666843,229718640,704194302,35009276]⟩,⟨[fr223,fr23,fr19,fr3,fr4,fr14,fr6,fr98,fr58,fr101,fr48,fr133,fr49,fr103],[5,102197285,279686617,539705726,259899119,856142610,53070055,87516430,287760794,(-99477497),198948989,(-99477497),45195985,96969899]⟩,⟨[fr223,fr1,fr23,fr19,fr3,fr14,fr6,fr101,fr116,fr48,fr133,fr49,fr119,fr106],[3,52509858,61318371,219791794,479762907,513685566,31842033,148232797,259899119,(-296469197),148232797,27117591,97757532,295691972]⟩,⟨[fr223,fr23,fr19,fr3,fr4,fr14,fr6,fr101,fr116,fr48,fr133,fr49,fr108,fr109],[3,61318371,187205950,382005375,97757532,513685566,31842033,17889421,96969899,(-35782445),17889421,27117591,(-17504638),(-52509858)]⟩,⟨[fr223,fr19,fr3,fr4,fr14,fr6,fr68,fr101,fr48,fr133,fr49,fr123,fr124,fr252],[3,513767175,382005375,97757532,513685566,31842033,229591326,114859320,122505825,114859320,27117591,193938446,17503286,290909697]⟩,⟨[fr223,fr23,fr19,fr3,fr4,fr14,fr6,fr98,fr101,fr116,fr48,fr133,fr49,fr134],[3,61318371,187205950,382005375,97757532,513685566,31842033,35005220,17889421,96969899,(-35782445),17889421,27117591,17504638]⟩]
private theorem frk12:FQ.allOk 13 frc12=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableE32_0_63:EvenRules53 32 ⟨157439337,28708200,-185136344,60427665,39249377,-99676442,-56097491,9602809,12518540,87817156,0,150000500,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 0 ζ h.q.hc h.q.hv.1 h.bi h.so re yn ez ezr erz d0x0 d1x0
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 re un yn ezr d0x0 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 3 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay ezr erz d0x0 d1x1 d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 4 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay d0x0 d1x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 5 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ez erz d0x0 d1x1 d3x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 10 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so un ut yn ez kwz d0x0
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
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so un ut yn hg d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.hv.1 h.q.hs re ie d3x0 d4x0 d5x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 1 ζ h.q.hc h.q.hi h.so re un ut yn hg hw d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 2 ζ h.q.hc h.bi re un ut yn hg ie d1x0 d3x0 d4x0 d5x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hg ie d2x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.hv.1 h.q.hv.2 hw d0x0 d2x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x3 d1x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn hg d1x0 d1x5 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 3 h.q.hv.2 hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 12 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 13 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn hg ie d3x0 d4x0 d5x0 d5x3 d5x5
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut uv yn hg hw d4x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 16 ζ h.q.hv.1 h.q.hv.2 h.bi h.so av ay cm hg ie lm la high.eq d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (12) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 17 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.pay.pole.1 ut yn cm hg la high.eq d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 18 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 19 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut yn ie la hw high.eq d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d3x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 20 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut yn ie high.eq high.w2 d0x1 d0x2 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 21 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ie la high.eq d0x1 d0x2 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·rcases step53 r (64) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 22 ζ h.q.hv.1 h.bi h.pay.pole.1 ut yn ie lm la high.w2 d2x0 d2x1 d3x0 d6x0
        ·rcases splitMultiple53 hb0 (by decide) (7) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 23 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ie la high.eq d2x0 d2x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 24 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d2x0 d2x1 d4x0 d5x0 d6x0 d7x0
       ·rcases step53 k (63) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 25 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya high.eq d2x0 d2x1 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 26 ζ h.bi h.pay.pole.1 ut ya high.eq d0x1 d0x2 d2x0 d2x1 d3x0 d4x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 27 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn high.eq high.w2 d2x0 d2x1 d4x0 d4x1 d4x5
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 28 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn cm ie la high.eq d0x2 d2x1
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.hi ay high.eq d0x1 d0x2 d1x0 d3x0 d4x0 d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so hg high.eq d0x2 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 29 ζ h.q.hc h.q.hi h.pay.pole.1 ut high.eq d0x1 d1x0 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pole.1 ut ay hg high.eq d0x2 d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 31 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay lm high.eq d0x1 d1x0 d2x0 d4x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.hi h.so h.pay.pole.1 ut yn lm la high.eq d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 1 ζ h.q.hi h.so h.pay.pole.1 ut yn lm la high.eq d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 2 ζ h.q.hi h.so h.pay.pole.1 ut yn cm lm la high.eq d0x1 d1x0 d2x0 d4x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 0 h.q.he.2 h.bi d0x1 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
  ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (21) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ay hg ie high.eq d0x1 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d6x0
       ·rcases step53 r (22) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie lm high.eq d0x1 d1x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 ay high.eq d0x1 d2x0 d3x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 5 h.q.he.1 ay high.eq d0x1 d2x0 d3x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 6 ie high.w2 d0x1 d4x0 d4x1
     ·rcases step53 k (21) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d4x0 d5x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 r (23) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 7 h.q.he.1 hg high.eq d0x1 d4x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 3 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ya ie lm high.w5 d2x0 d3x0 d5x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 h.q.he.2 d6x0 d7x0
         ·rcases step53 w (46) with d8x0|d8x0
          ·rcases step53 k (22) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 8 h.q.he.1 hg high.eq d0x1 d4x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk1 0 d6x0 d8x0 d9x0 d10x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 9 h.q.he.1 hg high.eq d0x1 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 4 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d2x0 d5x0 d7x0 d8x0 d10x0
          ·rcases step53 k (22) with d9x0|d9x0
           ·rcases step53 r (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 10 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d8x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 2 h.q.he.2 d10x0 d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 1 h.q.hv.1 h.b0 h.so ay ie high.eq d2x0 d8x0 d9x0 d11x0 d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d9x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d9x0 d11x0 d13x0
           ·rcases step53 r (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 10 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d8x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 2 h.q.he.2 d10x0 d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 5 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay hg ie hw high.eq d0x1 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 6 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d2x0 d5x0 d11x0 d12x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 3 ya d3x0 d5x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 7 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie lm high.eq d0x1 d2x0 d2x1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ay ie lm high.eq d0x1 d3x0
     ·rcases step53 k (63) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya ie high.eq d0x1 d2x0 d3x0 d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 w (129) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 8 ζ h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x1 d2x0 d2x1 d3x0 d5x0 d6x0
        ·rcases step53 r (65) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 9 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay high.eq high.w5 d2x0 d2x1 d5x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 6 ie high.w2 d0x1 d5x0 d5x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 10 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm ie lm high.eq d0x1 d2x1
  ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (21) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ay hg ie high.eq d0x1 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d6x0
       ·rcases step53 r (22) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie lm high.eq d0x1 d1x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 ay high.eq d0x1 d2x0 d3x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 5 h.q.he.1 ay high.eq d0x1 d2x0 d3x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 6 ie high.w2 d0x1 d4x0 d4x1
     ·rcases step53 k (21) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d4x0 d5x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 r (23) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 7 h.q.he.1 hg high.eq d0x1 d4x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 3 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ya ie lm high.w5 d2x0 d3x0 d5x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 h.q.he.2 d6x0 d7x0
         ·rcases step53 w (46) with d8x0|d8x0
          ·rcases step53 k (22) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 8 h.q.he.1 hg high.eq d0x1 d4x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk1 0 d6x0 d8x0 d9x0 d10x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 9 h.q.he.1 hg high.eq d0x1 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 4 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d2x0 d5x0 d7x0 d8x0 d10x0
          ·rcases step53 k (22) with d9x0|d9x0
           ·rcases step53 r (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 10 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d8x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 2 h.q.he.2 d10x0 d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 1 h.q.hv.1 h.b0 h.so ay ie high.eq d2x0 d8x0 d9x0 d11x0 d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d9x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d9x0 d11x0 d13x0
           ·rcases step53 r (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 10 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d8x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 2 h.q.he.2 d10x0 d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 5 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay hg ie hw high.eq d0x1 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 6 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d2x0 d5x0 d11x0 d12x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 3 ya d3x0 d5x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 7 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie lm high.eq d0x1 d2x0 d2x1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ay ie lm high.eq d0x1 d3x0
     ·rcases step53 k (63) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya ie high.eq d0x1 d2x0 d3x0 d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 w (129) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 8 ζ h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x1 d2x0 d2x1 d3x0 d5x0 d6x0
        ·rcases step53 r (65) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 9 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay high.eq high.w5 d2x0 d2x1 d5x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 6 ie high.w2 d0x1 d5x0 d5x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 10 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm ie lm high.eq d0x1 d2x1
theorem stableE32_1_63:EvenRules53 32 ⟨319817940,159896971,-247709093,65171688,58683459,-20439507,-70872284,10614011,17503286,50,0,150000500,257874,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so un ut yn ezr erz hz.hw
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut ue yn hg hw d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x3 d1x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 1 h.q.he.2 d1x3 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 yn hg ie d0x0 d1x0 d1x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 3 h.q.hv.2 hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 21 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 22 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn hg ie d3x0 d4x0 d5x0 d5x3 d5x5
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv yn hg hw d5x0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 25 ζ h.q.he.2 h.q.hv.1 h.q.ha h.bi un ut yn cm hg lm high.w2 d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 4 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so un ay lm high.eq d0x0 d1x0 d2x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 27 ζ h.q.hc h.q.hi h.bi h.so um ay lm high.eq high.w5 d0x0 d2x0 d3x0 d4x2
     ·rcases step53 k (21) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 28 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut yn hg la high.eq d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 11 high.eq d1x0 d2x0 d3x1 d4x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut yn ay high.eq d0x0 d2x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 30 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d5x0 d6x0
       ·rcases step53 w (43) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 31 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d2x0 d4x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ya hg high.eq d0x0 d5x0 d6x0 d7x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay high.eq d2x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d2x0 d3x1 d3x2 d6x0 d7x0
     ·rcases step53 a (2) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hi ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so hg high.eq d3x2 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 3 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d5x0 d6x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay hg high.eq d3x2 d5x0
       ·rcases step53 p (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk1 1 h.q.hi d0x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d7x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk1 1 h.q.hi d0x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.w5 d0x0 d1x0 d2x0 d4x0 d5x0 d7x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 12 h.q.he.1 ay high.eq d1x0 d2x0 d3x1 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so h.pay.pole.1 ut ay hg ie hw high.eq d3x1 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 8 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 9 ζ h.q.hc h.bi h.pay.pole.1 ut ya lm high.eq d0x0 d2x0 d3x1 d4x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d5x0 d6x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 12 h.q.he.1 ay high.eq d1x0 d2x0 d3x1 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so h.pay.pole.1 ut ay hg ie hw high.eq d3x1 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 8 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 9 ζ h.q.hc h.bi h.pay.pole.1 ut ya lm high.eq d0x0 d2x0 d3x1 d4x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d5x0 d6x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 11 ζ h.q.hi h.q.ha h.bi h.so un ut yn lm la high.eq d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 12 ζ h.q.hi h.q.ha h.bi h.so un ut yn lm la high.eq d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 13 ζ h.q.hi h.bi h.so un ut yn ya cm lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 14 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm hg high.eq d0x0 d0x1 d0x5 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 16 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (32) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 6 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 17 ζ h.q.hi h.bi h.so h.pay.pole.1 yn ie high.eq d0x0 d0x1 d0x5 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 18 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm high.eq high.w2 d0x0 d0x1 d0x5 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
