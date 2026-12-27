import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 120618320 (.sub (.v 0) (.v 1))) (.mul 10299356 (.v 1))) (.mul (-104591076) (.v 2))) (.mul 50107067 (.v 3))) (.mul 35313432 (.sub (.v 4) (.v 5)))) (.mul (-11408862) (.v 6))) (.mul (-48691922) (.sub (.v 7) (.v 5)))) (.mul 8229337 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 11794156 (.v 11))) (.mul 20000000500 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr3:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr5:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr6:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr11:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr13:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr14:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr15:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr17:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr18:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr19:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr20:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr21:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr22:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr23:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr24:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr25:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def fr26:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr27:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr28:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr29:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr30:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr31:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr32:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr33:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr35:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr36:FQ.R:=.le (.k 128) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr38:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fr39:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 120618320 (.sub (.v 0) (.v 1))) (.mul 10299356 (.v 1))) (.mul (-104591076) (.v 2))) (.mul 50107067 (.v 3))) (.mul 35313432 (.sub (.v 4) (.v 5)))) (.mul (-11408862) (.v 6))) (.mul (-48691922) (.sub (.v 7) (.v 5)))) (.mul 8229337 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 11794156 (.v 11))) (.mul 50 (.v 6))) (.mul 20000000500 (.v 10))) (.mul 113243 (.v 12))) (.k 0)
private noncomputable def fr40:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr41:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr42:FQ.R:=.le (.k 128) (.v 12)
private noncomputable def fr43:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.neg (.k 1)))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr45:FQ.R:=.le (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.mul 6 (.v 0))) (.mul 4 (.v 2))
private noncomputable def fr46:FQ.R:=.le (.v 4) (.v 3)
private noncomputable def fr47:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr48:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr49:FQ.R:=.le (.v 2) (.neg (.k 1))
private noncomputable def fr50:FQ.R:=.le (.mul 128 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr51:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr52:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr53:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr54:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr55:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr56:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr57:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k 0))
private noncomputable def fr58:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr59:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr60:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 128 (.k 0))
private noncomputable def fr61:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 6)
private noncomputable def fr62:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 0))
private noncomputable def fr63:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr64:FQ.R:=.le (.mul 128 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr65:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr66:FQ.R:=.le (.sub (.v 12) (.k 128)) (.v 11)
private noncomputable def fr67:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr68:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr69:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def fr70:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr71:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr72:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def fr73:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr74:FQ.R:=.le (.v 2) (.k 154)
private noncomputable def fr75:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 50))
private noncomputable def fr76:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr77:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k 1))
private noncomputable def fr78:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr79:FQ.R:=.le (.v 6) (.k 154)
private noncomputable def fr80:FQ.R:=.le (.mul 2 (.add (.k 50) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr81:FQ.R:=.le (.mul 128 (.add (.k 1) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr82:FQ.R:=.le (.v 3) (.k 76)
private noncomputable def fr83:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k 2))
private noncomputable def fr84:FQ.R:=.le (.v 7) (.k 154)
private noncomputable def fr85:FQ.R:=.le (.add (.k 76) (.k 1)) (.v 3)
private noncomputable def fr86:FQ.R:=.le (.add (.k 154) (.k 1)) (.v 7)
private noncomputable def fr87:FQ.R:=.eq (.v 12) (.k 128)
private noncomputable def fr88:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 1))
private noncomputable def fr89:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 128 (.k 2))
private noncomputable def fr90:FQ.R:=.le (.add (.k 154) (.k 1)) (.v 2)
private noncomputable def fr91:FQ.R:=.eq (.v 4) (.k 128)
private noncomputable def fr92:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fr93:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr94:FQ.R:=.eq (.v 12) (.mul 2 (.k 128))
private noncomputable def fr95:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fr96:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr97:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr98:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr99:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 128 (.k 2))
private noncomputable def fr100:FQ.R:=.eq (.v 7) (.mul 3 (.k 128))
private noncomputable def fr101:FQ.R:=.le (.mul 4 (.k 128)) (.v 7)
private noncomputable def fr102:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr103:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr104:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr105:FQ.R:=.le (.mul 128 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr106:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr107:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr108:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr109:FQ.R:=.eq (.v 5) (.mul 3 (.k 128))
private noncomputable def fr110:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 127))
private noncomputable def fr111:FQ.R:=.eq (.v 12) (.mul 3 (.k 128))
private noncomputable def fr112:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def fr113:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr114:FQ.R:=.le (.v 4) (.k 256)
private noncomputable def fr115:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k 7))
private noncomputable def fr116:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 4)
private noncomputable def fr117:FQ.R:=.le (.mul 128 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr118:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr119:FQ.R:=.le (.v 3) (.k 255)
private noncomputable def fr120:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr121:FQ.R:=.le (.add (.k 255) (.k 1)) (.v 3)
private noncomputable def fr122:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr123:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr124:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr125:FQ.R:=.le (.mul 4 (.k 128)) (.v 11)
private noncomputable def fr126:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def fr127:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr128:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 42))
private noncomputable def fr129:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def fr130:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr131:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr132:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr133:FQ.R:=.eq (.v 7) (.k 128)
private noncomputable def fr134:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr135:FQ.R:=.le (.k 128) (.v 8)
private noncomputable def fr136:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr137:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr138:FQ.R:=.le (.v 7) (.k 2)
private noncomputable def fr139:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 128 (.k 2))
private noncomputable def fr140:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr141:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr142:FQ.R:=.le (.v 8) (.k 2)
private noncomputable def fr143:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr144:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def fr145:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr146:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr147:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr148:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr149:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fr150:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr151:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr152:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr153:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr154:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr155:FQ.R:=.le (.k 128) (.v 9)
private noncomputable def fr156:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 7)) (.v 4))
private noncomputable def fr157:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.k 0)
private noncomputable def fr158:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr159:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr160:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr161:FQ.R:=.eq (.v 6) (.k 128)
private noncomputable def fr162:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def fr163:FQ.R:=.le (.mul 128 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr164:FQ.R:=.le (.v 4) (.add (.k 1) (.sub (.v 4) (.v 5)))
private noncomputable def fr165:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 4)) (.v 1))
private noncomputable def fr166:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 1)) (.v 3)) (.k 1)) (.v 2)) (.v 4)) (.k 0)
private noncomputable def fr167:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 1))
private noncomputable def fr168:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 0)
private noncomputable def fr169:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 128 (.k 2))
private noncomputable def fr170:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr171:FQ.R:=.le (.v 3) (.k 85)
private noncomputable def fr172:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def fr173:FQ.R:=.le (.v 3) (.k 173)
private noncomputable def fr174:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr175:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr176:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr177:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr178:FQ.R:=.eq (.v 5) (.k 128)
private noncomputable def fr179:FQ.R:=.le (.add (.k 173) (.k 1)) (.v 4)
private noncomputable def fr180:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 43))
private noncomputable def fr181:FQ.R:=.le (.v 3) (.k 174)
private noncomputable def fr182:FQ.R:=.le (.mul 2 (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr183:FQ.R:=.le (.v 7) (.k 174)
private noncomputable def fr184:FQ.R:=.le (.add (.k 174) (.k 1)) (.v 4)
private noncomputable def fr185:FQ.R:=.le (.v 2) (.k 89)
private noncomputable def fr186:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 0)
private noncomputable def fr187:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 44))
private noncomputable def fr188:FQ.R:=.eq (.v 9) (.k 128)
private noncomputable def fr189:FQ.R:=.le (.add (.k 174) (.k 1)) (.v 6)
private noncomputable def fr190:FQ.R:=.le (.v 3) (.k 86)
private noncomputable def fr191:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr192:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 4))
private noncomputable def fr193:FQ.R:=.le (.v 2) (.k 86)
private noncomputable def fr194:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr195:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr196:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr197:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr198:FQ.R:=.le (.sub (.v 7) (.v 8)) (.v 7)
private noncomputable def fr199:FQ.R:=.eq (.v 9) (.mul 3 (.k 128))
private noncomputable def fr200:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def fr201:FQ.R:=.le (.v 7) (.k 513)
private noncomputable def fr202:FQ.R:=.eq (.v 6) (.mul 3 (.k 128))
private noncomputable def fr203:FQ.R:=.le (.v 2) (.k 257)
private noncomputable def fr204:FQ.R:=.le (.add (.k 513) (.k 1)) (.v 4)
private noncomputable def fr205:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 0)
private noncomputable def fr206:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 128))
private noncomputable def fr207:FQ.R:=.le (.mul 2 (.add (.k 128) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr208:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 324969157 (.sub (.v 0) (.v 1))) (.mul 162472158 (.v 1))) (.mul (-250649348) (.v 2))) (.mul 71175335 (.v 3))) (.mul 54149939 (.sub (.v 4) (.v 5)))) (.mul (-125324674) (.v 6))) (.mul (-71690598) (.sub (.v 7) (.v 5)))) (.mul 10785068 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 18049058 (.v 11))) (.mul 20000000500 (.v 10))) (.k 0)
private noncomputable def fr209:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr210:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr211:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr212:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr213:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr214:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def fr215:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def fr216:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def fr217:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr218:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 324969157 (.sub (.v 0) (.v 1))) (.mul 162472158 (.v 1))) (.mul (-250649348) (.v 2))) (.mul 71175335 (.v 3))) (.mul 54149939 (.sub (.v 4) (.v 5)))) (.mul (-125324674) (.v 6))) (.mul (-71690598) (.sub (.v 7) (.v 5)))) (.mul 10785068 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 18049058 (.v 11))) (.mul 107146881 (.v 6))) (.mul 20000000500 (.v 10))) (.mul 5026 (.v 12))) (.k 0)
private noncomputable def fr219:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr220:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr221:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def fr222:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr223:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 128 (.k 0))
private noncomputable def fr224:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def fr225:FQ.R:=.le (.v 4) (.add (.v 3) (.v 0))
private noncomputable def fr226:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def fr227:FQ.R:=.le (.mul 128 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fr228:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr229:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr230:FQ.R:=.le (.v 2) (.k 3)
private noncomputable def fr231:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fr232:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1))
private noncomputable def fr233:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr234:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def fr235:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def fr236:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 2))
private noncomputable def fr237:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr238:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr239:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 42))
private noncomputable def fr240:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 42))
private noncomputable def fr241:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def fr242:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 1)) (.v 3)) (.v 2)) (.v 4))
private noncomputable def fr243:FQ.R:=.le (.v 0) (.k 85)
private noncomputable def fr244:FQ.R:=.le (.mul 128 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3)))
private noncomputable def fr245:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 3)
private noncomputable def fr246:FQ.R:=.le (.v 7) (.k 171)
private noncomputable def fr247:FQ.R:=.le (.add (.k 171) (.k 1)) (.v 7)
private noncomputable def fr248:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr249:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr250:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 4)))
private noncomputable def fr251:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def fr252:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr253:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr254:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 0))
private noncomputable def fr255:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def fr256:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 43))
private noncomputable def fr257:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def fr258:FQ.R:=.le (.mul 2 (.add (.k 43) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr259:FQ.R:=.le (.v 2) (.k 106)
private noncomputable def fr260:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr261:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 51))
private noncomputable def fr262:FQ.R:=.le (.mul 2 (.add (.k 51) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr263:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 128))
private noncomputable def fr264:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2278871317 (.sub (.v 0) (.v 1))) (.mul 1039323764 (.v 1))) (.mul (-1175189937) (.v 2))) (.mul 543944485 (.v 3))) (.mul 415837544 (.sub (.v 4) (.v 5)))) (.mul (-959781429) (.v 6))) (.mul (-547214650) (.sub (.v 7) (.v 5)))) (.mul 92465117 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 134647870 (.v 11))) (.mul 20000000500 (.v 10))) (.k 0)
private noncomputable def fr265:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2278871317 (.sub (.v 0) (.v 1))) (.mul 1039323764 (.v 1))) (.mul (-1175189937) (.v 2))) (.mul 543944485 (.v 3))) (.mul 415837544 (.sub (.v 4) (.v 5)))) (.mul (-959781429) (.v 6))) (.mul (-547214650) (.sub (.v 7) (.v 5)))) (.mul 92465117 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 134647870 (.v 11))) (.mul 515896669 (.v 6))) (.mul 20000000500 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr266:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr267:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr268:FQ.R:=.le (.mul 128 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr269:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr270:FQ.R:=.le (.v 3) (.k 3)
private noncomputable def fr271:FQ.R:=.le (.v 2) (.k 256)
private noncomputable def fr272:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr273:FQ.R:=.le (.v 3) (.k 256)
private noncomputable def fr274:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 3)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr122,fr123,fr124],[1,1,1]⟩,⟨[fr70,fr186,fr187],[1,1,1]⟩,⟨[fr70,fr205,fr206],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr16,fr53,fr248,fr19],[2,1,1,3]⟩]
private theorem frk1:FQ.allOk 3 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr106,fr5,fr145,fr19,fr56],[3,2,1,1,2]⟩,⟨[fr212,fr222,fr223,fr18,fr216],[2,1,1,3,2]⟩,⟨[fr16,fr53,fr271,fr127,fr272],[2,1,3,1,3]⟩]
private theorem frk2:FQ.allOk 4 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr70,fr71,fr72,fr73,fr74,fr75],[1,1,2,(-1),1,1]⟩,⟨[fr88,fr89,fr90,fr91,fr92,fr93],[2,1,5,4,2,1]⟩,⟨[fr212,fr213,fr214,fr215,fr216],[1,2,2,1,1]⟩,⟨[fr107,fr225,fr226,fr147,fr227],[2,2,2,(-2),1]⟩,⟨[fr107,fr225,fr230,fr147,fr227],[2,2,2,(-2),1]⟩,⟨[fr44,fr107,fr225,fr19,fr227],[2,2,2,2,1]⟩,⟨[fr44,fr107,fr225,fr226,fr227],[2,2,2,2,1]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr44,fr45,fr46,fr47,fr48,fr49,fr50],[12,2,12,12,10,22,7]⟩,⟨[fr106,fr44,fr107,fr4,fr108,fr109,fr110],[5,3,3,3,1,(-4),6]⟩,⟨[fr106,fr4,fr126,fr108,fr127,fr53,fr128],[19,6,8,2,3,3,12]⟩,⟨[fr106,fr16,fr146,fr131,fr147,fr148],[2,1,1,1,(-3),1]⟩,⟨[fr150,fr146,fr153,fr147,fr148],[1,1,1,(-5),1]⟩,⟨[fr2,fr126,fr172,fr166,fr168,fr173,fr169],[2,4,(-2),2,2,2,1]⟩,⟨[fr106,fr44,fr107,fr177,fr178,fr179,fr180],[2,5,5,1,4,5,4]⟩,⟨[fr2,fr126,fr172,fr166,fr168,fr181,fr169],[2,4,(-2),2,2,2,1]⟩,⟨[fr44,fr107,fr150,fr177,fr178,fr184,fr185],[5,3,2,1,4,5,4]⟩,⟨[fr172,fr241,fr178,fr242,fr243,fr244],[1,1,2,1,2,1]⟩,⟨[fr44,fr250,fr251,fr252,fr178,fr253,fr254],[4,2,1,3,2,1,2]⟩,⟨[fr212,fr126,fr172,fr260,fr222,fr169,fr261],[5,6,(-3),(-3),1,1,5]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr48,fr2,fr3,fr44,fr59,fr60,fr61,fr62],[2,7,3,1,1,1,3,2]⟩,⟨[fr2,fr44,fr59,fr78,fr79,fr80,fr81,fr82],[14,2,2,6,4,6,3,10]⟩,⟨[fr44,fr107,fr149,fr150,fr151,fr152,fr153,fr128],[6,4,2,2,2,3,3,3]⟩,⟨[fr44,fr107,fr47,fr159,fr160,fr161,fr162,fr163],[10,4,6,2,2,8,10,5]⟩,⟨[fr2,fr164,fr149,fr165,fr166,fr167,fr168,fr169],[4,2,4,(-2),4,2,6,3]⟩,⟨[fr44,fr107,fr47,fr159,fr161,fr193,fr194,fr163],[10,4,6,2,8,10,2,5]⟩,⟨[fr44,fr107,fr150,fr151,fr152,fr202,fr203,fr204],[3,2,1,1,3,2,3,3]⟩,⟨[fr44,fr107,fr47,fr159,fr161,fr163,fr258,fr259],[10,4,6,2,8,5,2,10]⟩,⟨[fr106,fr107,fr152,fr146,fr147,fr148,fr202,fr263],[3,1,(-1),1,(-5),(-1),(-2),3]⟩,⟨[fr106,fr7,fr151,fr152,fr146,fr202,fr127,fr110],[80,24,7,(-3),3,(-34),12,51]⟩,⟨[fr44,fr107,fr150,fr151,fr152,fr202,fr271,fr153],[6,1,5,2,3,(-2),3,3]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr2,fr3,fr34,fr44,fr96,fr97,fr98,fr99,fr100],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[fr2,fr3,fr34,fr44,fr96,fr97,fr98,fr99,fr101],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[fr16,fr129,fr130,fr127,fr131,fr53,fr132,fr133,fr134],[8,6,3,1,3,4,9,6,6]⟩,⟨[fr44,fr129,fr150,fr197,fr130,fr153,fr134],[3,1,3,1,2,2,1]⟩,⟨[fr16,fr129,fr130,fr53,fr132,fr133,fr127,fr131,fr134],[8,6,3,4,9,6,1,3,6]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr48,fr16,fr2,fr44,fr59,fr135,fr136,fr137,fr138,fr139],[10,1,7,3,3,8,(-4),5,1,3]⟩,⟨[fr2,fr3,fr44,fr59,fr135,fr78,fr136,fr157,fr171,fr139],[14,4,2,2,4,2,(-2),2,2,1]⟩,⟨[fr2,fr3,fr44,fr59,fr135,fr78,fr136,fr157,fr190,fr139],[14,4,2,2,4,2,(-2),2,2,1]⟩,⟨[fr48,fr2,fr3,fr238,fr44,fr59,fr135,fr136,fr239,fr139],[5,7,3,3,1,1,6,(-3),5,1]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr2,fr3,fr44,fr59,fr154,fr155,fr78,fr156,fr157,fr158,fr139],[21,4,3,3,1,8,5,(-4),5,1,3]⟩,⟨[fr2,fr44,fr59,fr154,fr78,fr156,fr188,fr189,fr190,fr191,fr192],[7,1,1,3,3,3,6,4,2,3,3]⟩,⟨[fr2,fr3,fr44,fr59,fr198,fr78,fr156,fr157,fr199,fr200,fr119],[21,8,3,3,1,1,(-2),1,(-4),1,6]⟩]
private theorem frk8:FQ.allOk 10 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11],[3,35382468,316575810,166699910,24436933,232157903,98798989,59212620,24688011,34226586,47276777,60049377522]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr12,fr13,fr8,fr14,fr10,fr15],[1,11794156,547023352,198929710,96940474,110318964,20014919082,1540092,8229337,11408862,(-61627042),232157903]⟩,⟨[fr0,fr1,fr16,fr5,fr12,fr17,fr13,fr8,fr10,fr18,fr19,fr20],[1,11794156,10299356,110318964,20014919082,11408862,1540092,8229337,48691922,98798989,104591076,24787352]⟩,⟨[fr0,fr1,fr5,fr12,fr13,fr21,fr14,fr22,fr10,fr23,fr19,fr24,fr25],[1,11794156,110318964,20014919082,1540092,87944880,554753,10854109,(-138051947),87944880,82328105,162511270,79715543]⟩,⟨[fr0,fr1,fr5,fr6,fr12,fr13,fr21,fr14,fr10,fr23,fr18,fr19,fr26],[2,23588312,198929710,21708218,40029838164,3080184,2524381,22817724,70626864,2524381,129948943,99531556,13934293]⟩,⟨[fr0,fr1,fr16,fr5,fr12,fr8,fr10,fr23,fr27,fr28,fr29,fr30,fr31],[1,11794156,10299356,110318964,20016459174,8229337,(-148906056),98798989,104591076,98798989,3080184,11408862,184219488]⟩,⟨[fr0,fr1,fr2,fr3,fr5,fr6,fr12,fr13,fr21,fr14,fr10,fr32,fr33],[1,11794156,66248872,38671550,80129080,30189884,20014919082,1540092,8229337,11408862,68583500,58310799,33270068]⟩,⟨[fr0,fr1,fr34,fr2,fr3,fr5,fr7,fr13,fr8,fr21,fr22,fr35,fr36],[2,23588312,148023274,309499110,176999266,220637928,80059676328,40032918348,3080184,13378490,170840998,13378490,50107067]⟩,⟨[fr0,fr1,fr2,fr3,fr5,fr6,fr7,fr13,fr8,fr14,fr37,fr38],[3,35382468,306786157,191136843,232157903,98798989,120089514492,60049377522,24688011,34226586,58663519,52970148]⟩,⟨[fr208,fr1,fr16,fr2,fr5,fr6,fr8,fr21,fr9,fr22,fr35,fr10,fr11],[4,72196232,78426100,4800,649986796,1200,4030077,39110195,8058954,493239742,39110195,(-284698940),80086282544]⟩,⟨[fr208,fr1,fr16,fr5,fr12,fr7,fr8,fr9,fr37,fr10,fr209],[1,18049058,162471558,162496999,20021570636,246619871,10785068,125324674,600,(-71174735),142865933]⟩,⟨[fr208,fr1,fr2,fr6,fr12,fr13,fr21,fr14,fr22,fr10,fr23,fr210,fr211],[2,36098116,2033839916,324993998,40039111795,4029477,21570136,628416660,303372980,486067190,21570136,1014193244,681140292]⟩,⟨[fr208,fr1,fr16,fr2,fr5,fr6,fr12,fr13,fr21,fr14,fr10,fr23,fr63],[2,36098116,303372980,5453428,236940088,88053910,40039111795,4029477,21570136,154536484,12187014,21570136,96112864]⟩,⟨[fr208,fr1,fr16,fr5,fr12,fr13,fr21,fr35,fr10,fr32,fr19,fr63,fr170],[2,36098116,39211250,324993998,40039111795,4029477,142865333,142866533,(-142349470),1200,501298696,250649348,121295197]⟩,⟨[fr208,fr1,fr40,fr16,fr5,fr6,fr12,fr13,fr10,fr19,fr63,fr176],[6,108294348,571460132,403369216,689250128,285731866,120117335385,12088431,144411722,360968624,180487912,64710408]⟩,⟨[fr208,fr1,fr16,fr5,fr12,fr8,fr217,fr27,fr29,fr30,fr31,fr209],[1,18049058,91296823,162496999,20021570636,10785068,71175335,108298678,4029477,125324674,54149939,71690598]⟩,⟨[fr208,fr1,fr34,fr16,fr2,fr5,fr7,fr13,fr8,fr21,fr22,fr35,fr36],[2,36098116,1200,39212450,2400,324993998,80078223590,40043141272,4029477,17540659,250650548,17540659,71175335]⟩,⟨[fr208,fr1,fr40,fr16,fr5,fr6,fr7,fr13,fr8,fr14,fr37,fr38],[6,108294348,390979420,583849928,689250128,285731866,240234670770,120129423816,64710408,360968624,180487912,162449817]⟩,⟨[fr264,fr1,fr2,fr5,fr6,fr8,fr21,fr14,fr9,fr22,fr35,fr10,fr11],[2,269295740,1557861670,2444537792,34557314,44055221,140875013,69113428,53553128,1796896302,140875013,(-1018774342),40369861468]⟩,⟨[fr264,fr1,fr16,fr2,fr5,fr12,fr7,fr8,fr9,fr37,fr10,fr209],[1,134647870,1039323164,744372921,1239547553,20184930734,1866009730,92465117,959781429,600,(-543943885),1091159135]⟩,⟨[fr264,fr1,fr2,fr5,fr6,fr12,fr13,fr21,fr14,fr22,fr10,fr23,fr210],[2,269295740,1884455474,2373706007,105389099,40316308340,53553128,184930234,25846764,1893716094,(-1062041006),184930234,212495355]⟩,⟨[fr264,fr1,fr40,fr2,fr44,fr5,fr6,fr12,fr13,fr21,fr35,fr10,fr63],[3,403943610,1812456002,99345793,750722788,3563136546,906228901,60474462510,80329692,277395351,277395351,180624347,1066888285]⟩,⟨[fr264,fr1,fr34,fr2,fr3,fr5,fr7,fr13,fr8,fr21,fr22,fr35,fr36],[2,269295740,1200,1592418984,103670742,2479095106,80632616680,40369861468,53553128,131377106,1919564058,131377106,543944485]⟩,⟨[fr264,fr1,fr40,fr2,fr44,fr5,fr6,fr7,fr13,fr8,fr37,fr38],[3,403943610,2879344287,839066729,238625205,2866108729,1091159135,120948925020,60554792202,277395351,697027817,623756316]⟩]
private theorem frk9:FQ.allOk 12 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr39,fr1,fr40,fr2,fr3,fr41,fr5,fr6,fr7,fr13,fr8,fr42,fr43],[1,11794156,11408812,24044027,75121143,58663519,96940474,13378490,40029838164,20016459174,8229337,113243,17656716]⟩,⟨[fr39,fr1,fr16,fr6,fr7,fr13,fr51,fr8,fr42,fr52,fr18,fr19,fr53],[1,11794156,10942982,24787302,40041246976,20016459174,11408812,8229337,113243,23904620,532463,5441868,85531662]⟩,⟨[fr39,fr1,fr5,fr17,fr7,fr13,fr8,fr42,fr54,fr55,fr18,fr19,fr56],[1,11794156,144522940,35313432,40029838164,20016459174,8229337,113243,23904620,48691922,50107067,80686456,34203976]⟩,⟨[fr39,fr1,fr40,fr3,fr5,fr6,fr12,fr8,fr42,fr57,fr27,fr58,fr29],[6,70764936,68452872,333399820,464315806,197597978,120098755044,49376022,679458,47276777,(-496245276),117327038,18481104]⟩,⟨[fr39,fr1,fr2,fr3,fr5,fr6,fr7,fr13,fr8,fr42,fr54,fr57,fr63],[6,70764936,496245276,284525654,464315806,197597978,240179028984,120098755044,49376022,679458,48874166,47276777,117327038]⟩,⟨[fr39,fr1,fr40,fr2,fr3,fr5,fr6,fr7,fr13,fr8,fr42,fr52,fr64],[2,23588312,22817624,48088054,150242286,193880948,26756980,80059676328,40032918348,16458674,226486,117327038,23350087]⟩,⟨[fr39,fr2,fr3,fr5,fr6,fr65,fr21,fr66,fr42,fr54,fr67,fr68,fr69,fr11],[12,791200887,693923989,866703597,144160833,12320736,98752044,141529872,47182028,137479466,117903641,156481569,283660662,240197510088]⟩,⟨[fr39,fr2,fr3,fr6,fr12,fr13,fr8,fr66,fr42,fr54,fr68,fr76,fr69,fr77],[6,2118854424,748841460,274151888,120089514492,9240552,49376022,70764936,459206290,125428076,193880948,617423626,(-193880948),317711635]⟩,⟨[fr39,fr40,fr16,fr5,fr12,fr13,fr8,fr66,fr42,fr83,fr84,fr85,fr19],[1,11408812,10299356,110318964,20014919082,1540092,8229337,11794156,11907399,17656716,13378490,85420499,104591076]⟩,⟨[fr39,fr40,fr3,fr5,fr6,fr12,fr8,fr66,fr42,fr69,fr83,fr27,fr28,fr29],[10,114088120,633884392,734750664,368438976,200164591740,82293370,117941560,353728066,(-117327038),117903641,(-1061729536),(-117327038),30801840]⟩,⟨[fr39,fr1,fr40,fr2,fr3,fr6,fr12,fr13,fr21,fr69,fr83,fr86,fr87,fr82],[2,23588312,22817624,1094046704,420677144,220637928,40029838164,3080184,16458674,16458674,43542769,226798296,32690862,253976184]⟩,⟨[fr39,fr1,fr40,fr5,fr6,fr12,fr13,fr21,fr69,fr83,fr86,fr87,fr85,fr19],[2,23588312,22817624,210338572,10299356,40029838164,3080184,16458674,16458674,43542769,16459724,32690862,166700960,167984728]⟩,⟨[fr39,fr2,fr3,fr6,fr12,fr13,fr8,fr54,fr68,fr76,fr69,fr83,fr94,fr95],[6,2118854424,748841460,274151888,120089514492,9240552,49376022,125428076,193880948,617423626,(-193880948),317711635,(-459206290),(-70764936)]⟩,⟨[fr39,fr1,fr40,fr3,fr102,fr5,fr12,fr13,fr8,fr69,fr103,fr104,fr105,fr87],[10,117941560,498372216,126787304,10359166,1103189640,200149190820,15400920,82293370,373924930,229780864,384284096,250535335,746717430]⟩,⟨[fr39,fr40,fr2,fr3,fr5,fr6,fr12,fr13,fr8,fr68,fr69,fr104,fr94,fr95],[6,92379562,212584614,238846266,417615632,56344250,120089514492,9240552,49376022,93976951,23926690,117903641,(-23591014),(-70764936)]⟩,⟨[fr39,fr2,fr5,fr12,fr13,fr8,fr54,fr67,fr68,fr103,fr111,fr112,fr113,fr114],[6,1072057470,361271382,120089514492,9240552,49376022,530997798,50107067,150321201,141830331,(-248284350),23588312,399022402,771444874]⟩,⟨[fr39,fr2,fr3,fr5,fr6,fr12,fr13,fr8,fr54,fr68,fr69,fr111,fr112,fr115],[30,3185188608,1891936422,1852270878,753335814,600447572460,46202760,246880110,9716754,351981114,(-351981114),(-943242638),117941560,353710923]⟩,⟨[fr39,fr40,fr3,fr5,fr12,fr13,fr21,fr69,fr103,fr111,fr112,fr25,fr116,fr117],[30,342264360,380361912,3309568920,600447572460,46202760,2274627078,2274627078,689342592,4309973746,117941560,2027746968,3458556864,751606005]⟩,⟨[fr39,fr40,fr2,fr3,fr5,fr6,fr12,fr13,fr118,fr69,fr111,fr112,fr26,fr119],[3,34226436,1167425076,473134056,78940830,252016062,60044757246,4620276,105940296,(-105940296),(-235808633),11794156,130628307,353710923]⟩,⟨[fr39,fr40,fr5,fr12,fr13,fr69,fr104,fr120,fr111,fr112,fr113,fr26,fr121,fr19],[3,28014804,330956892,60044757246,4620276,73037883,57588849,15449034,122147725,11794156,32902413,24688011,150321201,298324194]⟩,⟨[fr39,fr2,fr3,fr5,fr6,fr12,fr13,fr8,fr66,fr68,fr69,fr104,fr120,fr125],[18,914892528,901297922,1252846896,169032750,360268543476,27721656,148128066,141521766,281930853,71780070,261331361,92379562,70773042]⟩,⟨[fr39,fr1,fr16,fr12,fr13,fr69,fr140,fr19,fr53,fr141,fr87,fr142,fr26,fr105],[6,70764936,1414952624,120089514492,9240552,592793934,345621352,973167808,661913784,1105316928,1184908410,592793934,49376022,150321201]⟩,⟨[fr39,fr1,fr40,fr16,fr2,fr6,fr12,fr13,fr21,fr42,fr69,fr143,fr53,fr83],[2,23588312,422058440,60097336,365037600,193460040,40029838164,3080184,16458674,366549954,(-183161734),199620408,27177888,143352973]⟩,⟨[fr39,fr1,fr16,fr12,fr13,fr21,fr67,fr69,fr140,fr19,fr53,fr87,fr144,fr105],[6,70764936,248229200,120089514492,9240552,49376022,184219488,592793934,38588872,666135328,661913784,448030458,9240552,150321201]⟩,⟨[fr39,fr16,fr6,fr12,fr13,fr8,fr67,fr68,fr69,fr140,fr19,fr53,fr94,fr95],[36,467290666,691776423,720537086952,55443312,296256132,353710923,210150783,850981986,51048158,208618070,2859404715,(-141546084),(-424589616)]⟩,⟨[fr39,fr16,fr6,fr12,fr13,fr8,fr67,fr68,fr69,fr140,fr19,fr53,fr111,fr112],[36,467290666,691776423,720537086952,55443312,296256132,353710923,210150783,850981986,51048158,208618070,2859404715,(-16212),141529872]⟩,⟨[fr39,fr16,fr6,fr12,fr13,fr8,fr66,fr67,fr68,fr69,fr140,fr19,fr53,fr125],[36,467290666,691776423,720537086952,55443312,296256132,283043532,353710923,210150783,850981986,51048158,208618070,2859404715,141546084]⟩,⟨[fr39,fr1,fr5,fr12,fr13,fr21,fr54,fr67,fr69,fr141,fr87,fr170,fr19,fr105],[2,23588312,220637928,40029838164,3080184,60265454,116733812,45777508,197597978,93773928,211859438,43806780,92448340,50107067]⟩,⟨[fr39,fr1,fr3,fr5,fr12,fr13,fr118,fr54,fr69,fr174,fr175,fr87,fr176,fr105],[6,70764936,350003168,661913784,120089514492,9240552,21271026,252450744,(-21271026),122812992,25092544,448030458,70647048,150321201]⟩,⟨[fr39,fr1,fr5,fr12,fr13,fr21,fr54,fr69,fr174,fr175,fr87,fr182,fr183,fr105],[26,306648056,2868293064,520387896132,40042392,213962762,2377836852,213962762,392511572,341531124,1995027494,864849448,392253092,651391871]⟩,⟨[fr39,fr1,fr2,fr3,fr6,fr12,fr13,fr21,fr42,fr54,fr76,fr69,fr195,fr83],[2,23588312,1094046704,216696472,220637928,40029838164,3080184,16458674,420905730,203980672,27177888,(-210339622),226798296,170530861]⟩,⟨[fr39,fr1,fr3,fr5,fr12,fr13,fr21,fr54,fr69,fr174,fr175,fr87,fr196,fr105],[30,353824680,784506184,3309568920,600447572460,46202760,246880110,2110018296,246880110,543417912,243207800,2664034578,635823432,751606005]⟩]
private theorem frk10:FQ.allOk 13 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr39,fr2,fr3,fr5,fr6,fr12,fr13,fr21,fr54,fr67,fr69,fr195,fr94,fr95],[6,642643533,425202779,511592583,150321201,120089514492,9240552,49376022,243702406,143352973,310632636,168802305,(-23591014),(-70764936)]⟩,⟨[fr39,fr2,fr5,fr6,fr12,fr13,fr118,fr54,fr69,fr195,fr111,fr112,fr26,fr201],[6,212584614,511592583,150321201,120089514492,9240552,519179730,238846266,(-826478868),307299138,(-1700813818),23588312,568555752,1275608337]⟩,⟨[fr39,fr2,fr3,fr5,fr6,fr12,fr13,fr21,fr54,fr69,fr174,fr111,fr112,fr207],[30,1525194615,877392783,2557962915,751606005,600447572460,46202760,246880110,779110092,246880110,92454309,624297046,117941560,936465834]⟩,⟨[fr39,fr2,fr3,fr5,fr6,fr12,fr13,fr21,fr66,fr54,fr67,fr69,fr195,fr125],[6,642643533,425202779,511592583,150321201,120089514492,9240552,49376022,47173922,243702406,143352973,310632636,168802305,23591014]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr6,fr7,fr13,fr51,fr8,fr42,fr52,fr19],[2,36098116,261569,74293768,253818663,71175335,80114317607,40043141272,36094017,21570136,10052,72205861,216597356]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr12,fr8,fr42,fr27,fr58,fr219,fr29,fr106],[1,18049058,18177793,162472158,162496999,20021570636,10785068,5026,250649348,54149939,71690598,4029477,72205861]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr12,fr8,fr42,fr27,fr58,fr29,fr220,fr221],[1,18049058,18177793,162472158,162496999,20021570636,10785068,5026,250649348,54149939,4029477,71690598,71175335]⟩,⟨[fr218,fr1,fr16,fr5,fr6,fr12,fr8,fr42,fr54,fr224,fr27,fr29,fr63],[1,18049058,55063108,90806401,71690598,20021570636,10785068,5026,35972146,72205861,(-72085190),4029477,54149939]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr7,fr13,fr228,fr8,fr42,fr229,fr211,fr57],[1,18049058,35718452,162472158,162496999,40289761143,20021570636,250649348,10785068,5026,142865933,17540659,35845299]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr7,fr13,fr228,fr8,fr42,fr52,fr211,fr64],[2,36098116,71436904,39212450,324993998,80579522286,40043141272,501298696,21570136,10052,285731866,35081318,71175335]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr6,fr7,fr13,fr8,fr42,fr52,fr229,fr19],[1,18049058,18177793,73240901,144956340,17540659,40039111795,20021570636,10785068,5026,54149939,36094017,180486712]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr12,fr8,fr42,fr229,fr27,fr219,fr29,fr57],[2,36098116,36355586,324944316,324993998,40043141272,21570136,10052,180487912,501298696,35081318,8058954,54149939]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr7,fr13,fr228,fr8,fr42,fr231,fr232,fr57],[1,18049058,35718452,162472158,162496999,40289761143,20021570636,250649348,10785068,5026,142865933,17540659,35845299]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr7,fr13,fr228,fr8,fr42,fr52,fr232,fr64],[2,36098116,71436904,39212450,324993998,80579522286,40043141272,501298696,21570136,10052,285731866,35081318,71175335]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr6,fr7,fr13,fr8,fr42,fr52,fr231,fr19],[1,18049058,18177793,73240901,144956340,17540659,40039111795,20021570636,10785068,5026,54149939,36094017,180486712]⟩,⟨[fr218,fr1,fr16,fr5,fr12,fr8,fr42,fr54,fr233,fr234,fr27,fr219,fr29],[1,18049058,198444304,162496999,20021570636,10785068,5026,35972146,54149939,72205861,214677202,71690598,4029477]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr7,fr13,fr228,fr8,fr42,fr235,fr236,fr57],[1,18049058,35718452,162472158,162496999,40289761143,20021570636,250649348,10785068,5026,142865933,17540659,35845299]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr7,fr13,fr228,fr8,fr42,fr52,fr236,fr64],[2,36098116,71436904,39212450,324993998,80579522286,40043141272,501298696,21570136,10052,285731866,35081318,71175335]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr6,fr7,fr13,fr228,fr8,fr42,fr52,fr237],[2,36098116,261569,110387785,253818663,71175335,80294820946,40043141272,216597356,21570136,10052,72205861,36094017]⟩,⟨[fr218,fr40,fr2,fr102,fr5,fr7,fr13,fr8,fr66,fr42,fr67,fr103,fr240,fr105],[6,1267568560,1924886304,117637350,974981994,240234670770,120129423816,64710408,108294348,265174304,39212450,857195598,1197714252,213526005]⟩,⟨[fr218,fr1,fr34,fr16,fr5,fr6,fr65,fr21,fr67,fr69,fr19,fr141,fr87,fr11],[6,108294348,165840244,387814809,761455989,213526005,8058954,64710408,53322043,216617583,641733114,221584959,219916838,120129423816]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr6,fr12,fr13,fr8,fr42,fr68,fr69,fr19,fr83],[10,180490580,1290018,551956752,908099664,355894502,200195558975,20147385,107850680,361026084,180487912,(-180487912),360963824,180505739]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr12,fr13,fr8,fr21,fr69,fr19,fr87,fr245,fr83],[4,72196232,72711172,649888632,649987996,80078223590,8058954,8058954,35081318,35081318,1002597392,70142532,536382414,125840537]⟩,⟨[fr218,fr1,fr16,fr5,fr12,fr13,fr21,fr69,fr19,fr141,fr87,fr104,fr25,fr105],[2,36098116,324944316,324993998,40039111795,4029477,35718452,160725159,501298696,161362293,321440266,125006707,14148316,71175335]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr12,fr13,fr21,fr69,fr19,fr87,fr245,fr26,fr83],[4,72196232,72711172,649888632,649987996,80078223590,8058954,35081318,35081318,1002597392,70142532,536382414,8058954,125840537]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr12,fr13,fr118,fr42,fr69,fr19,fr26,fr246,fr105],[2,36098116,36355586,324944316,324993998,40039111795,4029477,250650548,501311148,(-250650548),501298696,272220684,536382414,71175335]⟩,⟨[fr218,fr1,fr40,fr16,fr2,fr5,fr6,fr12,fr13,fr21,fr69,fr87,fr247,fr83],[2,36098116,36355586,52723632,43142672,188883656,136110342,40039111795,4029477,21570136,21570136,43130220,144169296,64935007]⟩,⟨[fr218,fr1,fr16,fr5,fr12,fr13,fr21,fr69,fr19,fr87,fr104,fr120,fr247,fr105],[6,108294348,357680408,974981994,120117335385,12088431,64710408,881372460,1195319818,1762714764,508085782,308576270,840838914,213526005]⟩,⟨[fr218,fr1,fr16,fr5,fr12,fr13,fr69,fr19,fr141,fr87,fr140,fr142,fr26,fr105],[6,108294348,1974886604,974981994,120117335385,12088431,857195598,2003922916,1609147242,1714361040,500026828,857195598,64710408,213526005]⟩,⟨[fr218,fr1,fr40,fr16,fr2,fr5,fr6,fr12,fr13,fr21,fr42,fr69,fr143,fr83],[2,36098116,613032770,341062224,331481264,44714360,280279638,40039111795,4029477,21570136,533546964,(-266768456),288338592,209104303]⟩,⟨[fr218,fr1,fr16,fr5,fr12,fr13,fr21,fr174,fr19,fr141,fr87,fr144,fr105,fr249],[10,180490580,196062250,1624969990,200195558975,20147385,107850680,285731866,2506493480,110325276,1142877204,107850680,355876675,500011078]⟩,⟨[fr218,fr1,fr40,fr2,fr6,fr12,fr13,fr21,fr42,fr54,fr76,fr69,fr195,fr83],[2,36098116,28346314,1123720976,324993998,40039111795,4029477,21570136,622975684,325043680,44714360,(-311482816),333052952,253818663]⟩]
private theorem frk11:FQ.allOk 13 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr218,fr1,fr5,fr12,fr13,fr21,fr54,fr67,fr69,fr19,fr141,fr87,fr105,fr255],[2,36098116,324993998,40039111795,4029477,21570136,120027210,148323842,466541662,381271486,8058954,339777904,161580233,180809796]⟩,⟨[fr218,fr1,fr5,fr12,fr13,fr118,fr67,fr69,fr19,fr87,fr195,fr26,fr256,fr257],[2,36098116,324993998,40039111795,4029477,18438934,108314772,224943289,501298696,16617438,81562093,40009070,153521279,142350670]⟩,⟨[fr218,fr1,fr34,fr16,fr5,fr12,fr13,fr21,fr69,fr174,fr19,fr87,fr182,fr257],[2,36098116,44790004,203133256,324993998,40039111795,4029477,21570136,21570136,24362212,501298696,140579068,32421166,142350670]⟩,⟨[fr218,fr16,fr5,fr6,fr7,fr13,fr8,fr67,fr68,fr69,fr103,fr19,fr94,fr95],[6,294685898,724978532,177048548,240234670770,120129423816,64710408,72589301,36477457,181290446,35327137,508483520,(-36100816),(-108294348)]⟩,⟨[fr218,fr16,fr5,fr6,fr7,fr13,fr8,fr67,fr68,fr69,fr103,fr19,fr111,fr112],[6,294685898,724978532,177048548,240234670770,120129423816,64710408,72589301,36477457,181290446,35327137,508483520,(-2700),36098116]⟩,⟨[fr218,fr16,fr5,fr6,fr7,fr13,fr8,fr66,fr67,fr68,fr69,fr103,fr19,fr125],[6,294685898,724978532,177048548,240234670770,120129423816,64710408,72193532,72589301,36477457,181290446,35327137,508483520,36100816]⟩,⟨[fr218,fr16,fr5,fr6,fr12,fr8,fr66,fr54,fr69,fr27,fr28,fr29,fr83,fr262],[6,601168958,707304212,267677782,120129423816,64710408,108294348,161691574,54162252,271493386,54162252,24176862,54151777,270758332]⟩,⟨[fr218,fr1,fr40,fr16,fr5,fr12,fr8,fr69,fr103,fr27,fr28,fr29,fr105,fr87],[2,36098116,36355586,146150178,324993998,40043141272,21570136,106937728,178794138,(-213877856),106937728,8058954,71175335,213865404]⟩,⟨[fr218,fr40,fr16,fr5,fr6,fr12,fr8,fr69,fr103,fr27,fr28,fr29,fr94,fr95],[6,109066758,367275199,761455989,213526005,120129423816,64710408,36111844,180505739,(-72230888),36111844,24176862,(-36100816),(-108294348)]⟩,⟨[fr218,fr16,fr5,fr6,fr12,fr8,fr54,fr69,fr27,fr28,fr29,fr111,fr112,fr207],[6,980231397,761455989,213526005,120129423816,64710408,432450459,216617583,217341609,216617583,24176862,361008778,36098116,541517217]⟩,⟨[fr218,fr40,fr16,fr5,fr6,fr12,fr8,fr66,fr69,fr103,fr27,fr28,fr29,fr125],[6,109066758,367275199,761455989,213526005,120129423816,64710408,72193532,36111844,180505739,(-72230888),36111844,24176862,36100816]⟩,⟨[fr265,fr1,fr40,fr16,fr41,fr6,fr7,fr13,fr8,fr42,fr19,fr53,fr43],[1,134647870,443884760,1187712182,697027817,131377106,40316308340,20184930734,92465117,50,649681513,1108170447,207918772]⟩,⟨[fr265,fr1,fr2,fr266,fr6,fr7,fr13,fr51,fr8,fr42,fr267,fr53,fr268],[6,807887220,5881537490,218401918,3233169278,244561158600,121109584404,2663308560,554790702,300,4462964532,4204116040,193342607]⟩,⟨[fr265,fr1,fr40,fr2,fr5,fr6,fr17,fr7,fr13,fr8,fr42,fr57,fr56],[6,807887220,1269252926,1678133458,7126273092,2182318270,1394055634,241897850040,121109584404,554790702,300,550484815,1871306044]⟩,⟨[fr265,fr1,fr40,fr16,fr5,fr7,fr13,fr8,fr42,fr19,fr269,fr211,fr57],[1,134647870,575261866,1039323764,1239547553,40316308340,20184930734,92465117,50,1175189937,1091159135,131377106,273607325]⟩,⟨[fr265,fr1,fr40,fr2,fr3,fr5,fr6,fr7,fr13,fr8,fr42,fr63,fr106],[1,134647870,28047216,1068774199,55105536,692332903,547214650,40316308340,20184930734,92465117,50,415837544,550484815]⟩,⟨[fr265,fr1,fr40,fr16,fr5,fr6,fr7,fr13,fr8,fr42,fr52,fr19,fr221],[1,134647870,443884760,360732008,1108170447,131377106,40316308340,20184930734,92465117,50,415837544,649681513,281190273]⟩,⟨[fr265,fr1,fr40,fr16,fr5,fr6,fr12,fr8,fr42,fr27,fr58,fr29,fr57],[6,807887220,2663308560,1871306044,5254967048,2182318270,121109584404,554790702,300,(-1678133458),1394055634,321318768,550484815]⟩,⟨[fr265,fr1,fr40,fr16,fr5,fr7,fr13,fr228,fr8,fr42,fr229,fr211,fr57],[1,134647870,575261866,1039323764,1239547553,41491498277,20184930734,1175189937,92465117,50,1091159135,131377106,273607325]⟩,⟨[fr265,fr1,fr40,fr3,fr5,fr7,fr13,fr228,fr8,fr42,fr52,fr211,fr64],[2,269295740,1150523732,103670742,2479095106,82879325812,40369861468,2246709132,184930234,100,2182318270,262754212,543944485]⟩,⟨[fr265,fr1,fr40,fr16,fr5,fr6,fr7,fr13,fr8,fr42,fr52,fr229,fr19],[1,134647870,443884760,360732008,1108170447,131377106,40316308340,20184930734,92465117,50,415837544,281190273,649681513]⟩,⟨[fr265,fr1,fr40,fr16,fr5,fr12,fr8,fr42,fr63,fr270,fr27,fr219,fr29],[1,134647870,28047216,1039323764,1239547553,20184930734,92465117,50,415837544,550484815,1175189937,547214650,53553128]⟩,⟨[fr265,fr1,fr40,fr16,fr5,fr6,fr7,fr13,fr228,fr8,fr42,fr52,fr231],[1,134647870,443884760,360732008,1108170447,131377106,40965989853,20184930734,649681513,92465117,50,415837544,281190273]⟩,⟨[fr265,fr40,fr2,fr3,fr5,fr7,fr13,fr8,fr66,fr42,fr103,fr240,fr105],[2,3332842002,6482563948,103670742,2479095106,80632616680,40369861468,184930234,269295740,269295840,2182318270,2445072482,543944485]⟩,⟨[fr265,fr1,fr40,fr16,fr2,fr5,fr6,fr7,fr13,fr8,fr42,fr68,fr69,fr83],[10,1346478700,3044791966,2189472984,4655629942,6899537568,2707826694,403163083400,201849307340,924651170,2788111768,1394055634,(-1394055634),1382159903]⟩,⟨[fr265,fr1,fr16,fr5,fr7,fr13,fr21,fr67,fr69,fr174,fr19,fr141,fr87,fr105],[2,269295740,81259492,2479095106,80632616680,40369861468,184930234,522211947,1751566075,86150439,2350379874,193256695,1758886018,543944485]⟩,⟨[fr265,fr40,fr16,fr5,fr6,fr7,fr13,fr8,fr67,fr68,fr69,fr19,fr94,fr95],[12,3100886398,1798071639,10767332907,2420096091,483795700080,242219168808,1109581404,1382159903,843570819,3302908890,1047611604,(-538596872),(-1615774440)]⟩,⟨[fr265,fr2,fr3,fr5,fr65,fr8,fr54,fr67,fr68,fr69,fr111,fr112,fr114,fr11],[18,4256808,958386605,12520855224,321318768,1664372106,295968841,3390394156,4895500365,4954363335,(-5268625294),807887220,7902925809,363328753212]⟩,⟨[fr265,fr2,fr5,fr12,fr13,fr8,fr54,fr67,fr68,fr103,fr111,fr112,fr114,fr113],[6,6393024204,4173618408,120948925020,160659384,554790702,311012226,543944485,1631833455,1651454445,(-2714369720),269295740,4870093382,798542846]⟩,⟨[fr265,fr40,fr16,fr2,fr5,fr6,fr7,fr13,fr8,fr68,fr69,fr111,fr112,fr115],[30,9134375898,6568418952,13966889826,20698612704,8123480082,1209489250200,605547922020,2773953510,4182166902,(-4182166902),(-11057292704),1346478700,4146479709]⟩,⟨[fr265,fr40,fr16,fr5,fr7,fr13,fr21,fr69,fr19,fr111,fr112,fr116,fr25,fr117],[6,2663308560,6235942584,7437285318,241897850040,121109584404,6546954810,6546954810,7051139622,12555317840,269295740,12305646984,5992164108,1631833455]⟩,⟨[fr265,fr40,fr2,fr5,fr6,fr7,fr13,fr67,fr69,fr111,fr112,fr116,fr26,fr273],[3,1276548744,2379739557,2242315317,1476327342,120948925020,60554792202,55105536,165316608,(-159084818),134647870,1082196024,277395351,1320821229]⟩]
private theorem frk12:FQ.allOk 13 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr265,fr40,fr16,fr5,fr7,fr13,fr21,fr69,fr174,fr19,fr111,fr112,fr26,fr274],[3,689619484,1512884302,3718642659,120948925020,60554792202,36556960,36556960,321017398,3525569811,1087887622,134647870,240838391,1631833455]⟩,⟨[fr265,fr40,fr16,fr5,fr6,fr7,fr13,fr8,fr66,fr67,fr68,fr69,fr19,fr125],[12,3100886398,1798071639,10767332907,2420096091,483795700080,242219168808,1109581404,1077177568,1382159903,843570819,3302908890,1047611604,538596872]⟩,⟨[fr265,fr40,fr16,fr5,fr6,fr12,fr8,fr66,fr42,fr69,fr27,fr28,fr29,fr83],[10,4438847600,2189472984,8293593202,4101882328,201849307340,924651170,1346478700,4134590468,(-1394055634),(-4655629942),(-1394055634),535531280,1382159903]⟩,⟨[fr265,fr1,fr40,fr16,fr5,fr12,fr8,fr69,fr103,fr27,fr28,fr29,fr105,fr87],[6,807887220,2663308560,2134060256,7437285318,121109584404,554790702,2445072482,4101882328,(-9356389690),2445072482,321318768,1631833455,4890144664]⟩,⟨[fr265,fr40,fr16,fr5,fr6,fr12,fr8,fr69,fr103,fr27,fr28,fr29,fr94,fr95],[6,2663308560,1590115771,5805451863,1631833455,121109584404,554790702,269294542,1382159903,(-5004833810),269294542,321318768,(-269298436),(-807887220)]⟩,⟨[fr265,fr40,fr16,fr5,fr6,fr12,fr8,fr69,fr103,fr27,fr28,fr29,fr111,fr112],[6,2663308560,1590115771,5805451863,1631833455,121109584404,554790702,269294542,1382159903,(-5004833810),269294542,321318768,(-2696),269295740]⟩,⟨[fr265,fr40,fr16,fr5,fr6,fr12,fr8,fr66,fr69,fr103,fr27,fr28,fr29,fr125],[6,2663308560,1590115771,5805451863,1631833455,121109584404,554790702,538588784,269294542,1382159903,(-5004833810),269294542,321318768,269298436]⟩]
private theorem frk13:FQ.allOk 13 frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableE128_0_63:EvenRules53 128 ⟨120618320,10299356,-104591076,50107067,35313432,-11408862,-48691922,8229337,11794156,50,0,20000000500,113243,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 0 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.so un yn ezr d0x0 d1x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.pay.pole.1 ut yn ez d0x0 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 r (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 re ut yn d0x0 d2x0 d3x0 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 3 ζ h.q.hc h.bi h.pay.pole.1 ut ay ez erz d0x0 d1x1 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 4 ζ h.q.hc h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn d0x0 d1x1 d3x0 d3x1 d3x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 7 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 8 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with d0x0|d0x0
  ·rcases step53 w (1) with d1x0|d1x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK h.bi h.so un ut yn hg d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.hv.1 h.q.hs re ie d1x0 d2x0 d3x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 b (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 1 ζ h.q.hc h.q.hi h.so un ut ue yn hg hw d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 2 ζ h.q.hc h.bi re un ut yn hg ie d1x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn hg d0x0 d3x0 d3x2 d3x5
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 4 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hg ie d0x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hg hw d0x0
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 6 ζ h.q.hv.1 h.q.hv.2 h.bi h.so av ay cm hg ie lm la high.eq d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 w (154) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (50) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.he.2 h.q.ha hg high.eq d2x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 7 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut yn cm hg ie la hw high.eq d4x0
      ·rcases step53 k (76) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 h.b0 h.so ie d2x0 d3x0 d4x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 8 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut yn cm hg d1x0 d2x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 9 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn cm hg high.eq d1x0 d6x0 d6x1 d6x5
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 k (76) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay high.eq d1x0 d2x0 d3x0 d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 11 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ay high.eq d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 high.eq d1x0 d2x0 d3x0 d5x1 d5x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 12 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut yn ie la hw high.eq d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d3x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 13 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.pay.pole.1 ut yn high.eq high.w2 d0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 14 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn la high.eq d0x1 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases step53 r (256) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 15 ζ h.q.hv.1 h.bi h.pay.pole.1 ut yn ie lm la high.w2 d2x0 d2x1 d3x0 d5x0
       ·rcases splitMultiple53 hb0 (by decide) (7) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 16 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ie la high.eq d2x0 d2x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 17 ζ h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 ut ay high.eq high.w2 d2x0 d2x1 d4x0 d5x0 d6x0
      ·rcases step53 k (255) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 18 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya high.eq d2x0 d2x1 d4x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 19 ζ h.q.he.2 h.bi h.pay.pole.1 ut high.eq d0x1 d0x2 d2x0 d2x1 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 ya d4x0 d6x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 20 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn cm la high.eq d0x1 d0x2 d2x1
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.hi ay high.eq d0x1 d0x2 d1x0 d3x0 d4x0 d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so hg high.eq d0x2 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 21 ζ h.q.hc h.q.hi h.pay.pole.1 ut high.eq d0x1 d1x0 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 22 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pole.1 ut ay hg high.eq d0x2 d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 23 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay lm high.eq d0x1 d1x0 d2x0 d4x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 24 ζ h.q.hi h.so h.pay.pole.1 ut yn lm la high.eq d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 25 ζ h.q.hi h.so h.pay.pole.1 ut yn lm la high.eq d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 26 ζ h.q.hi h.so h.pay.pole.1 ut yn cm lm la high.eq d0x1 d1x0 d2x0 d4x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 0 h.q.he.2 h.bi d0x1 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
  ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 k (85) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ay hg ie high.eq d0x1 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d4x0 d5x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.he.1 ay hg high.eq d0x1 d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 27 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d1x0 d2x0 d3x0 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 ie high.w2 d0x1 d5x0 d5x1
     ·rcases step53 k (85) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d4x0 d5x0
      ·rcases step53 w (173) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 5 h.q.he.1 hg high.eq d0x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 28 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ya ie high.eq high.w5 d0x2 d2x0 d3x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 6 h.q.he.2 h.q.hv.1 h.q.hv.2 high.w5 d2x0 d5x0 d6x0
        ·rcases step53 w (174) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 7 h.q.he.1 hg high.eq d0x1 d4x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 29 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x2 d2x0 d6x0 d7x0 d8x0
         ·rcases step53 k (86) with d8x0|d8x0
          ·rcases step53 r (89) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 8 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d7x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 h.q.he.2 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 1 h.q.hv.1 h.b0 h.so ay ie high.eq d2x0 d7x0 d8x0 d10x0 d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d8x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d8x0 d10x0 d12x0
          ·rcases step53 r (89) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 8 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d7x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 h.q.he.2 d9x0 d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 30 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay hg ie hw high.eq d0x1 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 31 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x2 d2x0 d10x0 d11x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie lm high.eq d0x1 d2x0 d2x1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ay ie lm high.eq d0x1 d3x0
     ·rcases step53 k (255) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya ie high.eq d0x1 d2x0 d3x0 d4x0
      ·rcases step53 r (257) with d5x0|d5x0
       ·rcases step53 w (513) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 1 ζ h.q.hv.1 h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x1 d2x0 d2x1 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 6 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (128) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 2 h.q.he.2 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 2 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq high.w5 d2x0 d2x1 d6x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 3 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm ie lm high.eq d0x1 d2x1
  ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 k (85) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ay hg ie high.eq d0x1 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d4x0 d5x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.he.1 ay hg high.eq d0x1 d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 27 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d1x0 d2x0 d3x0 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 ie high.w2 d0x1 d5x0 d5x1
     ·rcases step53 k (85) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d4x0 d5x0
      ·rcases step53 w (173) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 5 h.q.he.1 hg high.eq d0x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 28 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ya ie high.eq high.w5 d0x2 d2x0 d3x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 6 h.q.he.2 h.q.hv.1 h.q.hv.2 high.w5 d2x0 d5x0 d6x0
        ·rcases step53 w (174) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 7 h.q.he.1 hg high.eq d0x1 d4x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 29 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x2 d2x0 d6x0 d7x0 d8x0
         ·rcases step53 k (86) with d8x0|d8x0
          ·rcases step53 r (89) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 8 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d7x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 h.q.he.2 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 1 h.q.hv.1 h.b0 h.so ay ie high.eq d2x0 d7x0 d8x0 d10x0 d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d8x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d8x0 d10x0 d12x0
          ·rcases step53 r (89) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 8 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d7x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 h.q.he.2 d9x0 d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 30 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay hg ie hw high.eq d0x1 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 31 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x2 d2x0 d10x0 d11x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie lm high.eq d0x1 d2x0 d2x1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ay ie lm high.eq d0x1 d3x0
     ·rcases step53 k (255) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya ie high.eq d0x1 d2x0 d3x0 d4x0
      ·rcases step53 r (257) with d5x0|d5x0
       ·rcases step53 w (513) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 1 ζ h.q.hv.1 h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x1 d2x0 d2x1 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 6 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (128) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 2 h.q.he.2 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 2 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq high.w5 d2x0 d2x1 d6x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 3 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm ie lm high.eq d0x1 d2x1
theorem stableE128_1_63:EvenRules53 128 ⟨324969157,162472158,-250649348,71175335,54149939,-125324674,-71690598,10785068,18049058,107146881,0,20000000500,5026,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 9 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so yn ay ezr erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 10 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 11 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 ut ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 12 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d3x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay az d0x0 d1x1 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut d0x0 d2x0 d3x0 d4x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
     exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn kz d2x0 d2x5 ve vr vw
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay az d0x0 d1x1 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut d0x0 d2x0 d3x0 d4x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
     exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn kz d2x0 d2x5 ve vr vw
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay az d0x0 d1x1 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut d0x0 d2x0 d3x0 d4x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
     exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn kz d2x0 d2x5 ve vr vw
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay az d0x0 d1x1 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut d0x0 d2x0 d3x0 d4x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
     exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn kz d2x0 d2x5 ve vr vw
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay az d0x0 d1x1 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut d0x0 d2x0 d3x0 d4x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
     exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn kz d2x0 d2x5 ve vr vw
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 16 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut ue yn hg hw d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x3 d1x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 1 h.q.he.2 d1x3 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 7 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 yn hg ie d0x0 d1x0 d1x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 3 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 4 h.q.hv.2 hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn hg ie d3x0 d4x0 d5x0 d5x3 d5x5
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv yn hg hw d5x0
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
  ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 19 ζ h.q.he.2 h.q.hv.1 h.q.ha h.bi un ut yn cm hg lm high.w2 d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 20 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so av ay lm high.eq d0x0 d1x0 d2x0 d3x0
     ·rcases step53 k (85) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 21 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut yn hg la high.eq d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 9 high.eq d1x0 d2x0 d3x1 d4x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 22 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut yn ay high.eq d0x0 d2x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 23 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x1 d5x0 d6x0
       ·rcases step53 w (171) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d2x0 d4x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ya hg high.eq d0x0 d5x0 d6x0 d7x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay high.eq d2x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 27 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d2x0 d3x1 d3x2 d6x0 d7x0
     ·rcases step53 a (2) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hi ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so hg high.eq d3x2 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 28 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d5x0 d6x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 29 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay hg high.eq d3x2 d5x0
       ·rcases step53 p (373) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk1 0 h.q.hi d0x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 30 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.w5 d0x0 d1x0 d2x0 d4x0 d5x0 d7x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk1 0 h.q.hi d0x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 30 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.w5 d0x0 d1x0 d2x0 d4x0 d5x0 d7x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 10 h.q.he.1 ay high.eq d1x0 d2x0 d3x1 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 31 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so h.pay.pole.1 ut ay hg ie hw high.eq d3x1 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·rcases step53 k (106) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 0 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 1 ζ h.q.hc h.bi h.pay.pole.1 ut ya lm high.eq d0x0 d2x0 d3x1 d4x0 d6x0 d7x0
        ·rcases step53 k (106) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 7 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d6x0 d7x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 10 h.q.he.1 ay high.eq d1x0 d2x0 d3x1 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 31 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so h.pay.pole.1 ut ay hg ie hw high.eq d3x1 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·rcases step53 k (106) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 0 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 1 ζ h.q.hc h.bi h.pay.pole.1 ut ya lm high.eq d0x0 d2x0 d3x1 d4x0 d6x0 d7x0
        ·rcases step53 k (106) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 7 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d6x0 d7x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 3 ζ h.q.hi h.bi h.so un ut yn lm la high.eq high.w2 d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 4 ζ h.q.hi h.bi h.so un ut yn lm la high.eq high.w2 d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 5 ζ h.q.hi h.bi h.so un ut yn cm lm la high.eq high.w2 d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 11 h.q.he.2 hg high.eq d0x1 d0x3 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 6 ζ h.q.hi h.bi h.so h.pay.pole.1 yn cm ie high.eq d0x0 d0x1 d0x5 d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 8 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (128) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 8 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 9 ζ h.q.hi h.bi h.so h.pay.pole.1 yn ie high.eq d0x0 d0x1 d0x5 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 10 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm high.eq high.w2 d0x0 d0x1 d0x5 d2x1
theorem stableE128_2_63:EvenRules53 128 ⟨2278871317,1039323764,-1175189937,543944485,415837544,-959781429,-547214650,92465117,134647870,515896669,0,20000000500,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 18 ζ h.q.hc h.q.hv.1 h.bi h.so yn ay ez ezr erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 19 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez erz d0x0 d1x1 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 ut ay az d0x0 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 ut ay az d0x0 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 ut ay az d0x0 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 ut ay az d0x0 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 ut ay az d0x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 22 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 23 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·rcases step53 b (0) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.so un ut yn hg d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 12 ζ h.q.hc h.q.hv.1 h.q.hs h.so un ut ue yn hg d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so re un ut yn hg d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 5 h.q.hv.1 h.q.hv.2 hw d2x0 d3x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut yn hg d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 6 h.q.hv.1 h.q.hv.2 hw d0x0 d4x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hg d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d1x0 d4x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 3 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 19 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 21 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d2x0 d3x0 d3x3 d3x5
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 22 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv yn hg hw d2x0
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
  ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 23 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi un ut yn cm hg high.w2 d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 24 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut yn hg la high.eq d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 25 ζ h.q.hc h.q.hi h.bi un ut ay lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 26 ζ h.q.he.2 h.q.hi h.bi h.so un ut yn lm la high.eq d0x0 d2x0 d2x1
    ·rcases step53 r (256) with d3x0|d3x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 27 ζ h.q.hv.1 h.q.hv.2 h.bi av yn ie lm la high.eq d2x0 d2x1 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (127) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 28 ζ h.q.hv.1 h.bi h.pay.pole.1 ut yn ie lm la high.w2 d2x0 d2x1 d3x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (127) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 9 h.q.he.2 h.q.ha lm high.eq high.w2 d2x0 d4x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 2 h.q.hi d0x0 d3x0 d4x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 10 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 10 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x0 d4x1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 29 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut yn la high.eq d2x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 30 ζ h.q.he.2 h.q.hi h.bi un ut ay high.eq d0x0 d2x0 d2x1 d3x0 d4x0 d5x0
      ·rcases step53 k (256) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 31 ζ h.q.he.2 h.q.hv.1 h.bi h.so un ut lm high.eq d2x0 d2x1 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 0 ζ h.q.he.2 h.q.hi h.bi un ut ay high.eq high.w5 d0x0 d2x0 d2x1 d4x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 1 ζ h.q.he.2 h.q.hi h.bi h.so un ut yn cm lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 2 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm hg high.eq d0x0 d0x1 d0x5 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 4 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 5 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 6 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm high.eq high.w2 d0x0 d0x1 d0x5 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
