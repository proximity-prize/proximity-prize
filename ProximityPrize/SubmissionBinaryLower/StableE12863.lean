import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsStableE12863
set_option linter.all false
set_option Elab.async false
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
end ProofsStableE12863

section ProofsStationaryG32Bound64
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35266273 (.sub (.v 0) (.v 1))) (.mul 2633261 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 7130991 (.v 3))) (.mul 8186014 (.sub (.v 4) (.v 5)))) (.mul (-15316406) (.v 6))) (.mul (-4349901) (.sub (.v 7) (.v 5)))) (.mul 216028 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 478639 (.v 11))) (.mul 256891 (.v 12))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr2:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr3:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr4:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr5:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr7:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr10:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr11:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr12:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr13:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr15:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr16:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr17:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def Bfr18:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def Bfr19:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def Bfr20:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr21:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def Bfr22:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def Bfr23:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 14)))
private noncomputable def Bfr24:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul 2 (.v 7)))
private noncomputable def Bfr25:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def Bfr26:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr27:FQ.R:=.le (.sub (.v 13) (.v 14)) (.mul 2 (.k 0))
private noncomputable def Bfr28:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr29:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def Bfr30:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr31:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr32:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def Bfr33:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr34:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def Bfr35:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def Bfr36:FQ.R:=.le (.add (.sub (.v 13) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr37:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 13))
private noncomputable def Bfr38:FQ.R:=.le (.neg (.k 32)) (.v 11)
private noncomputable def Bfr39:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def Bfr40:FQ.R:=.le (.mul (-4) (.k 32)) (.v 12)
private noncomputable def Bfr41:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def Bfr42:FQ.R:=.le (.mul (-8) (.k 32)) (.v 12)
private noncomputable def Bfr43:FQ.R:=.le (.mul 3 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr44:FQ.R:=.le (.mul (-12) (.k 32)) (.v 12)
private noncomputable def Bfr45:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr46:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr47:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def Bfr48:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def Bfr49:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35266273 (.sub (.v 0) (.v 1))) (.mul 2633261 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 7130991 (.v 3))) (.mul 8186014 (.sub (.v 4) (.v 5)))) (.mul (-15316406) (.v 6))) (.mul (-4349901) (.sub (.v 7) (.v 5)))) (.mul 216028 (.v 8))) (.mul 10562446 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-4226529) (.v 13))) (.mul 20 (.v 10))) (.mul 478639 (.v 11))) (.mul 256891 (.v 12))) (.k 0)
private noncomputable def Bfr50:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr51:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr52:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr53:FQ.R:=.le (.sub (.v 13) (.k 32)) (.v 8)
private noncomputable def Bfr54:FQ.R:=.le (.k 32) (.v 13)
private noncomputable def Bfr55:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def Bfr56:FQ.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def Bfr57:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35266273 (.sub (.v 0) (.v 1))) (.mul 2633261 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 7130991 (.v 3))) (.mul 8186014 (.sub (.v 4) (.v 5)))) (.mul (-15316406) (.v 6))) (.mul (-4349901) (.sub (.v 7) (.v 5)))) (.mul 216028 (.v 8))) (.mul 10562446 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-4226529) (.v 14))) (.mul 20 (.v 10))) (.mul 478639 (.v 11))) (.mul 256891 (.v 12))) (.k 0)
private noncomputable def Bfr58:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def Bfr59:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 13)
private noncomputable def Bfr60:FQ.R:=.le (.sub (.v 14) (.k 32)) (.v 8)
private noncomputable def Bfr61:FQ.R:=.le (.k 32) (.v 14)
private noncomputable def Bfr62:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def Bfr63:FQ.R:=.le (.add (.mul 2 (.v 14)) (.v 13)) (.add (.v 7) (.v 4))
private noncomputable def Bfr64:FQ.R:=.le (.v 13) (.v 4)
private noncomputable def Bfr65:FQ.R:=.le (.mul 2 (.k 32)) (.v 13)
private noncomputable def Bfr66:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def Bfr67:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 32)
private noncomputable def Bfr68:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def Bfr69:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr70:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 12)
private noncomputable def Bfr71:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def Bfr72:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def Bfr73:FQ.R:=.le (.mul 5 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr74:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr75:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def Bfr76:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def Bfr77:FQ.R:=.le (.mul (-5) (.k 32)) (.v 12)
private noncomputable def Bfr78:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 13) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def Bfr79:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def Bfr80:FQ.R:=.le (.v 14) (.k 32)
private noncomputable def Bfr81:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def Bfr82:FQ.R:=.le (.v 15) (.mul 2 (.k 32))
private noncomputable def Bfr83:FQ.R:=.le (.mul 2 (.k 32)) (.v 11)
private noncomputable def Bfr84:FQ.R:=.le (.mul 2 (.k 32)) (.v 12)
private noncomputable def Bfr85:FQ.R:=.le (.v 14) (.mul 2 (.k 32))
private noncomputable def Bfr86:FQ.R:=.le (.v 15) (.mul 3 (.k 32))
private noncomputable def Bfr87:FQ.R:=.le (.mul 9 (.k 32)) (.v 12)
private noncomputable def Bfr88:FQ.R:=.le (.v 14) (.mul 3 (.k 32))
private noncomputable def Bfr89:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr90:FQ.R:=.le (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.mul 6 (.v 0))) (.mul 4 (.v 2))
private noncomputable def Bfr91:FQ.R:=.le (.v 4) (.v 3)
private noncomputable def Bfr92:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr93:FQ.R:=.eq (.v 2) (.sub (.v 3) (.v 5))
private noncomputable def Bfr94:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr95:FQ.R:=.le (.v 2) (.neg (.k 1))
private noncomputable def Bfr96:FQ.R:=.eq (.v 13) (.k 32)
private noncomputable def Bfr97:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def Bfr98:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def Bfr99:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr100:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr101:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr102:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr103:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr104:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 11)
private noncomputable def Bfr105:FQ.R:=.le (.mul 2 (.k 32)) (.v 14)
private noncomputable def Bfr106:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 15))) (.v 12)
private noncomputable def Bfr107:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def Bfr108:FQ.R:=.le (.sub (.v 14) (.k 32)) (.v 11)
private noncomputable def Bfr109:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 14))) (.v 12)
private noncomputable def Bfr110:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr111:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def Bfr112:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr113:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def Bfr114:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 32))
private noncomputable def Bfr115:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 32))
private noncomputable def Bfr116:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 13)) (.v 0))
private noncomputable def Bfr117:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr118:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 13)) (.v 4))
private noncomputable def Bfr119:FQ.R:=.le (.mul (-9) (.k 32)) (.v 12)
private noncomputable def Bfr120:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def Bfr121:FQ.R:=.le (.mul (-6) (.k 32)) (.v 12)
private noncomputable def Bfr122:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 14))
private noncomputable def Bfr123:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr124:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def Bfr125:FQ.R:=.le (.mul (-3) (.k 32)) (.v 12)
private noncomputable def Bfr126:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def Bfr127:FQ.R:=.le (.mul 0 (.k 32)) (.v 12)
private noncomputable def Bfr128:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def Bfr129:FQ.R:=.eq (.v 14) (.k 32)
private noncomputable def Bfr130:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def Bfr131:FQ.R:=.le (.v 13) (.k 1)
private noncomputable def Bfr132:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def Bfr133:FQ.R:=.le (.k 2) (.v 13)
private noncomputable def Bfr134:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr135:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def Bfr136:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def Bfr137:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 32))
private noncomputable def Bfr138:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 11))
private noncomputable def Bfr139:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr140:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr141:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def Bfr142:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def Bfr143:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 32))
private noncomputable def Bfr144:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 11))
private noncomputable def Bfr145:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def Bfr146:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def Bfr147:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr148:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def Bfr149:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr150:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def Bfr151:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr152:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr153:FQ.R:=.eq (.v 14) (.mul 2 (.k 32))
private noncomputable def Bfr154:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def Bfr155:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 32))
private noncomputable def Bfr156:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 32))
private noncomputable def Bfr157:FQ.R:=.le (.mul 11 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr158:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr159:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr160:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr161:FQ.R:=.eq (.v 5) (.mul 2 (.k 32))
private noncomputable def Bfr162:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def Bfr163:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def Bfr164:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def Bfr165:FQ.R:=.eq (.v 4) (.mul 2 (.k 32))
private noncomputable def Bfr166:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 3))
private noncomputable def Bfr167:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr168:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def Bfr169:FQ.R:=.le (.v 13) (.k 0)
private noncomputable def Bfr170:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def Bfr171:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 13))
private noncomputable def Bfr172:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13))
private noncomputable def Bfr173:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 13)
private noncomputable def Bfr174:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr175:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr176:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr177:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def Bfr178:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr179:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr180:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def Bfr181:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr182:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def Bfr183:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr184:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def Bfr185:FQ.R:=.eq (.v 7) (.mul 2 (.k 32))
private noncomputable def Bfr186:FQ.R:=.le (.mul 11 (.k 32)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr187:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def Bfr188:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 15)
private noncomputable def Bfr189:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def Bfr190:FQ.R:=.le (.v 15) (.k 70)
private noncomputable def Bfr191:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def Bfr192:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr193:FQ.R:=.eq (.v 6) (.mul 2 (.k 32))
private noncomputable def Bfr194:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr195:FQ.R:=.le (.v 2) (.k 43)
private noncomputable def Bfr196:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 4)
private noncomputable def Bfr197:FQ.R:=.eq (.v 14) (.mul 3 (.k 32))
private noncomputable def Bfr198:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def Bfr199:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 32))
private noncomputable def Bfr200:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 32))
private noncomputable def Bfr201:FQ.R:=.eq (.v 5) (.mul 3 (.k 32))
private noncomputable def Bfr202:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 31))
private noncomputable def Bfr203:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr204:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr205:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.k 0)
private noncomputable def Bfr206:FQ.R:=.eq (.v 13) (.mul 3 (.k 32))
private noncomputable def Bfr207:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 8))
private noncomputable def Bfr208:FQ.R:=.le (.mul 17 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr209:FQ.R:=.le (.mul 4 (.k 32)) (.v 14)
private noncomputable def Bfr210:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def Bfr211:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5465953 (.v 3))) (.mul 6819610 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3221285) (.sub (.v 7) (.v 5)))) (.mul 138180 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 383907 (.v 11))) (.mul 2944 (.v 13))) (.mul 244161 (.v 12))) (.k 0)
private noncomputable def Bfr212:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def Bfr213:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr214:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5465953 (.v 3))) (.mul 6819610 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3221285) (.sub (.v 7) (.v 5)))) (.mul 138180 (.v 8))) (.mul 7981269 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3741856) (.v 13))) (.mul 20 (.v 10))) (.mul 383907 (.v 11))) (.mul 2944 (.v 14))) (.mul 244161 (.v 12))) (.k 0)
private noncomputable def Bfr215:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def Bfr216:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 31))
private noncomputable def Bfr217:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.neg (.k 9)))
private noncomputable def Bfr218:FQ.R:=.le (.mul 32 (.add (.neg (.k 9)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr219:FQ.R:=.eq (.v 13) (.mul 2 (.k 32))
private noncomputable def Bfr220:FQ.R:=.eq (.v 8) (.v 13)
private noncomputable def Bfr221:FQ.R:=.le (.mul 4 (.k 32)) (.v 13)
private noncomputable def Bfr222:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5465953 (.v 3))) (.mul 6819610 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3221285) (.sub (.v 7) (.v 5)))) (.mul 138180 (.v 8))) (.mul 7981269 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3741856) (.v 14))) (.mul 20 (.v 10))) (.mul 383907 (.v 11))) (.mul 2944 (.v 15))) (.mul 244161 (.v 12))) (.k 0)
private noncomputable def Bfr223:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def Bfr224:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def Bfr225:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def Bfr226:FQ.R:=.le (.v 3) (.k 14)
private noncomputable def Bfr227:FQ.R:=.le (.v 4) (.k 36)
private noncomputable def Bfr228:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 3)
private noncomputable def Bfr229:FQ.R:=.le (.k 32) (.v 4)
private noncomputable def Bfr230:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 32)
private noncomputable def Bfr231:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 3)) (.add (.v 2) (.v 1))
private noncomputable def Bfr232:FQ.R:=.le (.v 1) (.k 36)
private noncomputable def Bfr233:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def Bfr234:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def Bfr235:FQ.R:=.le (.add (.k 36) (.k 1)) (.v 4)
private noncomputable def Bfr236:FQ.R:=.le (.v 7) (.k 28)
private noncomputable def Bfr237:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 1)
private noncomputable def Bfr238:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 1))
private noncomputable def Bfr239:FQ.R:=.le (.v 0) (.k 16)
private noncomputable def Bfr240:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 7)
private noncomputable def Bfr241:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 3)
private noncomputable def Bfr242:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5465953 (.v 3))) (.mul 6819610 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3221285) (.sub (.v 7) (.v 5)))) (.mul 138180 (.v 8))) (.mul 7981269 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3741856) (.v 14))) (.mul 20 (.v 10))) (.mul 383907 (.v 11))) (.mul 2944 (.v 16))) (.mul 244161 (.v 12))) (.k 0)
private noncomputable def Bfr243:FQ.R:=.le (.neg (.k 32)) (.v 16)
private noncomputable def Bfr244:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5465953 (.v 3))) (.mul 6819610 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3221285) (.sub (.v 7) (.v 5)))) (.mul 138180 (.v 8))) (.mul 7981269 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3741856) (.v 13))) (.mul 20 (.v 10))) (.mul 383907 (.v 11))) (.mul 2944 (.v 15))) (.mul 244161 (.v 12))) (.k 0)
private noncomputable def Bfr245:FQ.R:=.le (.neg (.k 32)) (.v 15)
private noncomputable def Bfr246:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def Bfr247:FQ.R:=.le (.k 32) (.v 16)
private noncomputable def Bfr248:FQ.R:=.le (.k 32) (.v 15)
private noncomputable def Bfr249:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr250:FQ.R:=.le (.mul 3 (.k 32)) (.v 14)
private noncomputable def Bfr251:FQ.R:=.le (.sub (.v 14) (.mul 2 (.k 32))) (.v 15)
private noncomputable def Bfr252:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5465953 (.v 3))) (.mul 6819610 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3221285) (.sub (.v 7) (.v 5)))) (.mul 138180 (.v 8))) (.mul 7981269 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3741856) (.v 15))) (.mul 20 (.v 10))) (.mul 383907 (.v 11))) (.mul 2944 (.v 16))) (.mul 244161 (.v 12))) (.k 0)
private noncomputable def Bfr253:FQ.R:=.le (.mul (-2) (.k 32)) (.v 16)
private noncomputable def Bfr254:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 14))
private noncomputable def Bfr255:FQ.R:=.le (.sub (.v 13) (.v 14)) (.v 13)
private noncomputable def Bfr256:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 13)) (.v 4))
private noncomputable def Bfr257:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def Bfr258:FQ.R:=.eq (.v 15) (.k 32)
private noncomputable def Bfr259:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr260:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr261:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def Bfr262:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def Bfr263:FQ.R:=.le (.v 3) (.k 45)
private noncomputable def Bfr264:FQ.R:=.eq (.v 15) (.mul 2 (.k 32))
private noncomputable def Bfr265:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def Bfr266:FQ.R:=.le (.add (.k 45) (.k 1)) (.v 3)
private noncomputable def Bfr267:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr268:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr269:FQ.R:=.le (.v 2) (.k 45)
private noncomputable def Bfr270:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 6)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr271:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def Bfr272:FQ.R:=.le (.add (.k 45) (.k 1)) (.v 2)
private noncomputable def Bfr273:FQ.R:=.le (.v 8) (.k 32)
private noncomputable def Bfr274:FQ.R:=.le (.v 5) (.k 85)
private noncomputable def Bfr275:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def Bfr276:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr277:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr278:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def Bfr279:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr280:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr281:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr282:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def Bfr283:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr284:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr285:FQ.R:=.eq (.v 6) (.mul 3 (.k 32))
private noncomputable def Bfr286:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 32))
private noncomputable def Bfr287:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr288:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 21))
private noncomputable def Bfr289:FQ.R:=.le (.mul 32 (.add (.k 21) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr290:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 44))
private noncomputable def Bfr291:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr292:FQ.R:=.le (.v 7) (.k 176)
private noncomputable def Bfr293:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 22))
private noncomputable def Bfr294:FQ.R:=.le (.add (.k 176) (.k 1)) (.v 7)
private noncomputable def Bfr295:FQ.R:=.le (.mul 32 (.add (.k 22) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr296:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 46))
private noncomputable def Bfr297:FQ.R:=.le (.mul 2 (.add (.k 46) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr298:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 23))
private noncomputable def Bfr299:FQ.R:=.le (.mul 32 (.add (.k 23) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr300:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 48))
private noncomputable def Bfr301:FQ.R:=.le (.mul 2 (.add (.k 48) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr302:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 24))
private noncomputable def Bfr303:FQ.R:=.le (.mul 32 (.add (.k 24) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr304:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 50))
private noncomputable def Bfr305:FQ.R:=.le (.mul 2 (.add (.k 50) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr306:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 25))
private noncomputable def Bfr307:FQ.R:=.le (.mul 32 (.add (.k 25) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr308:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 52))
private noncomputable def Bfr309:FQ.R:=.le (.mul 2 (.add (.k 52) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr310:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 26))
private noncomputable def Bfr311:FQ.R:=.le (.mul 32 (.add (.k 26) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr279,Bfr100],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr99,Bfr100,Bfr101],[1,1,1]⟩,⟨[Bfr237,Bfr238,Bfr239],[1,1,2]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr66,Bfr67],[1,1]⟩]
private theorem Bfrk2:FQ.allOk 3 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr158,Bfr2,Bfr26,Bfr175,Bfr176],[3,2,1,1,2]⟩]
private theorem Bfrk3:FQ.allOk 4 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr163,Bfr164,Bfr165,Bfr166,Bfr167,Bfr168],[2,(-1),(-2),1,1,4]⟩,⟨[Bfr229,Bfr230,Bfr231,Bfr232,Bfr233,Bfr234],[12,1,6,10,(-6),2]⟩]
private theorem Bfrk4:FQ.allOk 5 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr89,Bfr90,Bfr91,Bfr92,Bfr93,Bfr94,Bfr95],[6,1,6,6,(-7),5,11]⟩,⟨[Bfr140,Bfr141,Bfr142,Bfr143,Bfr144,Bfr145,Bfr146],[10,12,(-6),1,10,(-6),2]⟩,⟨[Bfr158,Bfr89,Bfr159,Bfr16,Bfr160,Bfr161,Bfr162],[5,3,3,3,1,(-4),6]⟩,⟨[Bfr158,Bfr89,Bfr159,Bfr16,Bfr160,Bfr201,Bfr202],[5,3,3,3,1,(-4),6]⟩,⟨[Bfr158,Bfr20,Bfr276,Bfr280,Bfr281,Bfr284],[2,1,1,(-3),1,1]⟩,⟨[Bfr178,Bfr276,Bfr280,Bfr281,Bfr181],[1,1,(-5),1,1]⟩]
private theorem Bfrk5:FQ.allOk 6 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr89,Bfr159,Bfr191,Bfr178,Bfr192,Bfr193,Bfr194,Bfr195],[3,2,3,1,1,(-4),3,6]⟩,⟨[Bfr89,Bfr159,Bfr6,Bfr259,Bfr260,Bfr193,Bfr261,Bfr262],[3,3,5,1,(-1),(-6),1,9]⟩,⟨[Bfr158,Bfr6,Bfr259,Bfr260,Bfr276,Bfr193,Bfr277,Bfr262],[29,24,7,(-3),3,(-34),12,51]⟩,⟨[Bfr158,Bfr159,Bfr260,Bfr276,Bfr193,Bfr280,Bfr281,Bfr282],[3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[Bfr158,Bfr159,Bfr260,Bfr276,Bfr285,Bfr280,Bfr281,Bfr286],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem Bfrk6:FQ.allOk 7 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr15,Bfr28,Bfr14,Bfr89,Bfr110,Bfr111,Bfr112,Bfr113,Bfr114],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr15,Bfr28,Bfr14,Bfr89,Bfr110,Bfr111,Bfr112,Bfr113,Bfr115],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr89,Bfr177,Bfr178,Bfr179,Bfr180,Bfr181,Bfr182],[3,1,3,1,2,2,1]⟩,⟨[Bfr89,Bfr159,Bfr92,Bfr183,Bfr184,Bfr185,Bfr186,Bfr187],[12,8,4,4,12,8,3,12]⟩,⟨[Bfr267,Bfr183,Bfr184,Bfr185,Bfr186,Bfr174,Bfr268,Bfr269],[14,4,12,8,3,6,6,12]⟩]
private theorem Bfrk7:FQ.allOk 8 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr94,Bfr15,Bfr89,Bfr134,Bfr135,Bfr136,Bfr137,Bfr138,Bfr139],[7,5,2,2,6,(-3),1,1,3]⟩,⟨[Bfr267,Bfr184,Bfr185,Bfr186,Bfr174,Bfr270,Bfr271,Bfr272,Bfr273,Bfr274],[168,(-44),(-88),9,84,4,4,124,8,164]⟩]
private theorem Bfrk8:FQ.allOk 9 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13],[1,216028,29683602,2949410,20,2949710,3835513,5898221,3835813,2632662,(-1232171),478639,256891,5000000000]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr15,Bfr16,Bfr3,Bfr4,Bfr17,Bfr18,Bfr7,Bfr10,Bfr11,Bfr12,Bfr19],[2,432056,94632714,325064000,72938250,65266024,40,9996163887,3836113,125265526,(-56566222),957278,513782,172836288]⟩,⟨[Bfr0,Bfr1,Bfr20,Bfr2,Bfr4,Bfr17,Bfr5,Bfr6,Bfr8,Bfr10,Bfr11,Bfr12,Bfr21,Bfr22],[2,432056,5266522,65266024,40,10000000000,1,53593396,30632811,8699802,957278,513782,22960586,22961784]⟩,⟨[Bfr0,Bfr1,Bfr28,Bfr2,Bfr3,Bfr4,Bfr17,Bfr18,Bfr10,Bfr11,Bfr12,Bfr25,Bfr26,Bfr29],[2,432056,10041334,57612096,7653928,40,9996163887,3836113,1045874,957278,513782,15326154,20608576,30632812]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr2,Bfr4,Bfr17,Bfr18,Bfr7,Bfr9,Bfr10,Bfr11,Bfr12,Bfr25,Bfr30],[2,432056,2353208,65266024,40,9996163887,3836113,17695262,22961784,(-14261982),957278,513782,7672226,10024234]⟩,⟨[Bfr0,Bfr1,Bfr38,Bfr15,Bfr28,Bfr16,Bfr2,Bfr4,Bfr5,Bfr6,Bfr18,Bfr9,Bfr39,Bfr40],[4,864112,1914556,4706416,35390524,2396,130532048,80,15342056,39984655548,20000000000,45923568,(-7130991),1027564]⟩,⟨[Bfr0,Bfr1,Bfr38,Bfr15,Bfr28,Bfr16,Bfr2,Bfr4,Bfr5,Bfr6,Bfr18,Bfr9,Bfr41,Bfr42],[4,864112,1914556,4706416,35390524,2396,130532048,80,15342056,39984655548,20000000000,45923568,(-7130991),1027564]⟩,⟨[Bfr0,Bfr1,Bfr38,Bfr15,Bfr28,Bfr16,Bfr2,Bfr4,Bfr5,Bfr6,Bfr18,Bfr9,Bfr43,Bfr44],[4,864112,1914556,4706416,35390524,2396,130532048,80,15342056,39984655548,20000000000,45923568,7130991,1027564]⟩,⟨[Bfr0,Bfr1,Bfr38,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr7,Bfr45,Bfr46,Bfr47,Bfr48],[2,432056,957278,5265324,57620645,7645379,40,19992327774,10000000000,30632812,25647,15317605,2551661,513782]⟩]
private theorem Bfrk9:FQ.allOk 13 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr20,Bfr2,Bfr4,Bfr17,Bfr10,Bfr11,Bfr12,Bfr24,Bfr31,Bfr32,Bfr33,Bfr34,Bfr35],[1,216028,2633261,32633012,20,5000000000,(-18611883),478639,256891,11480892,30632811,11480892,3836113,15316406,26797897]⟩,⟨[Bfr0,Bfr1,Bfr28,Bfr2,Bfr3,Bfr4,Bfr17,Bfr18,Bfr7,Bfr9,Bfr10,Bfr11,Bfr12,Bfr36,Bfr37],[6,1296168,20659870,193444864,2353208,120,29988491661,11508339,30072708,61825728,12660242,2871834,1541346,50739772,25369886]⟩,⟨[Bfr49,Bfr38,Bfr50,Bfr28,Bfr51,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr53,Bfr54,Bfr55,Bfr56],[1,478639,4753960,12683744,7679265,31365803,1267209,20,10009044118,5000000000,12880231,216028,6196143,256891,5103322]⟩,⟨[Bfr49,Bfr38,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr53,Bfr54,Bfr39,Bfr44,Bfr56],[4,1914556,19015840,50734976,115224192,15307856,80,39995220392,20000000000,10564844,864112,45262612,522937,1027564,30652308]⟩,⟨[Bfr49,Bfr38,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr53,Bfr64,Bfr39,Bfr44,Bfr65],[4,1914556,19015840,20082668,115224192,15307856,80,40025872700,20000000000,41217152,864112,30652308,522937,1027564,14610304]⟩,⟨[Bfr49,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr53,Bfr64,Bfr68,Bfr69,Bfr70,Bfr11],[4,4405536,20082668,115224192,15307856,80,40025872700,20000000000,41217152,864112,16042004,14610304,2559755,1027564,1914556]⟩,⟨[Bfr49,Bfr38,Bfr50,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr52,Bfr53,Bfr71,Bfr64,Bfr72,Bfr70,Bfr43],[4,1914556,18318288,8440388,129834496,80,40104396584,20000000000,119741036,864112,697552,16042004,43133360,1027564,9864907]⟩,⟨[Bfr49,Bfr38,Bfr50,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr52,Bfr53,Bfr71,Bfr64,Bfr72,Bfr73,Bfr40],[4,1914556,18318288,8440388,129834496,80,40104396584,20000000000,119741036,864112,697552,16042004,43133360,6782215,1027564]⟩,⟨[Bfr49,Bfr38,Bfr50,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr52,Bfr53,Bfr71,Bfr64,Bfr72,Bfr74,Bfr44],[4,1914556,18318288,8440388,129834496,80,40104396584,20000000000,119741036,864112,697552,16042004,43133360,6782215,1027564]⟩,⟨[Bfr49,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr18,Bfr75,Bfr79,Bfr96,Bfr97,Bfr87,Bfr26,Bfr22],[1,216028,32512732,120280,20,4753960,9996163887,5000000000,1836920,797567,4226529,478639,256891,26961423,8727351]⟩,⟨[Bfr49,Bfr1,Bfr50,Bfr15,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr75,Bfr96,Bfr97,Bfr87,Bfr98],[2,432056,9507920,25369886,25367488,49949019,15317005,40,19992327774,10000000000,16372028,8453058,957278,513782,22989231]⟩,⟨[Bfr49,Bfr1,Bfr28,Bfr2,Bfr3,Bfr4,Bfr17,Bfr102,Bfr75,Bfr96,Bfr97,Bfr87,Bfr31,Bfr33,Bfr103],[1,216028,2111550,28806048,3826964,20,5000000000,2909117,522937,4226529,478639,256891,10304288,3836113,7663077]⟩,⟨[Bfr49,Bfr1,Bfr38,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr102,Bfr96,Bfr120,Bfr121,Bfr123],[4,864112,1914556,8446200,115224192,15307856,80,40025872700,20000000000,41217152,11636468,16906116,522937,1027564,30652308]⟩,⟨[Bfr49,Bfr1,Bfr38,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr102,Bfr96,Bfr126,Bfr127,Bfr147],[4,864112,1914556,8446200,115224192,15307856,80,40025872700,20000000000,41217152,11636468,16906116,522937,1027564,30652308]⟩,⟨[Bfr49,Bfr1,Bfr38,Bfr50,Bfr28,Bfr2,Bfr4,Bfr6,Bfr18,Bfr52,Bfr149,Bfr151,Bfr96,Bfr74,Bfr42],[12,2592336,5743668,26468404,106171572,391596144,240,119970097148,60000000000,16130504,61322914,15289558,111876580,21392973,3082692]⟩,⟨[Bfr49,Bfr1,Bfr38,Bfr50,Bfr28,Bfr2,Bfr4,Bfr6,Bfr18,Bfr52,Bfr149,Bfr151,Bfr96,Bfr44,Bfr152],[12,2592336,5743668,26468404,106171572,391596144,240,119970097148,60000000000,16130504,61322914,15289558,111876580,3082692,21392973]⟩,⟨[Bfr49,Bfr38,Bfr50,Bfr28,Bfr2,Bfr4,Bfr6,Bfr18,Bfr52,Bfr149,Bfr151,Bfr206,Bfr207,Bfr125,Bfr208],[12,5743668,26468404,106171572,391596144,240,119970097148,60000000000,16130504,61322914,15289558,110148356,864112,3082692,21392973]⟩,⟨[Bfr211,Bfr1,Bfr20,Bfr15,Bfr2,Bfr4,Bfr6,Bfr18,Bfr8,Bfr9,Bfr45,Bfr10,Bfr11,Bfr58,Bfr12],[1,138180,6988788,1201,15675775,20,10003598325,5000000000,3598325,8686637,601,(-5465352),383907,2944,244161]⟩,⟨[Bfr211,Bfr1,Bfr38,Bfr212,Bfr14,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr213,Bfr8,Bfr9,Bfr39,Bfr40],[4,552720,1535628,11776,2404,27952750,62703100,80,40014390898,20000000000,2402,14390898,34748952,(-5465953),976644]⟩,⟨[Bfr211,Bfr1,Bfr38,Bfr212,Bfr14,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr213,Bfr8,Bfr9,Bfr41,Bfr42],[4,552720,1535628,11776,2404,27952750,62703100,80,40014390898,20000000000,2402,14390898,34748952,(-5465953),976644]⟩,⟨[Bfr211,Bfr1,Bfr38,Bfr212,Bfr14,Bfr20,Bfr15,Bfr2,Bfr4,Bfr6,Bfr18,Bfr8,Bfr9,Bfr43,Bfr44],[4,552720,1535628,11776,2404,27955152,4804,62703100,80,40014393300,20000000000,14393300,34748952,5465953,976644]⟩,⟨[Bfr211,Bfr1,Bfr38,Bfr212,Bfr50,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr7,Bfr45,Bfr46,Bfr47,Bfr48],[2,276360,767814,5888,10179026,21171824,31351550,40,19992803350,10000000000,14390898,17374476,7196650,1944839,488322]⟩]
private theorem Bfrk10:FQ.allOk 14 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr4,Bfr17,Bfr18,Bfr23,Bfr7,Bfr9,Bfr10,Bfr11,Bfr12,Bfr24,Bfr25,Bfr26,Bfr27],[2,432056,65266024,40,9996163887,3836113,5012117,12683145,17949667,(-19274099),957278,513782,5012117,17696460,12683143,5012117]⟩,⟨[Bfr57,Bfr38,Bfr50,Bfr28,Bfr58,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr59,Bfr60,Bfr61,Bfr62,Bfr55,Bfr63],[20,9572780,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,4320560,103703828,2527379,5137820,91956924]⟩,⟨[Bfr57,Bfr38,Bfr50,Bfr28,Bfr58,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr59,Bfr60,Bfr61,Bfr39,Bfr44,Bfr63],[20,9572780,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,4320560,103703828,17940839,5137820,91956924]⟩,⟨[Bfr49,Bfr1,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr54,Bfr79,Bfr11,Bfr80,Bfr77,Bfr81],[2,432056,9507920,25890425,58135033,7130991,40,19997087259,10000000000,4759485,22199250,522937,957278,7663077,513782,7663077]⟩,⟨[Bfr49,Bfr1,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr54,Bfr79,Bfr85,Bfr83,Bfr84,Bfr81],[2,432056,9507920,25890425,58135033,7130991,40,19997087259,10000000000,4759485,22199250,522937,7663077,957278,513782,7663077]⟩,⟨[Bfr49,Bfr1,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr54,Bfr79,Bfr88,Bfr83,Bfr87,Bfr81],[2,432056,9507920,25890425,58135033,7130991,40,19997087259,10000000000,4759485,22199250,522937,7663077,957278,513782,7663077]⟩,⟨[Bfr49,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr18,Bfr53,Bfr75,Bfr107,Bfr108,Bfr65,Bfr109,Bfr81],[1,3492339,7519291,28806048,3826964,20,1261621,9996163887,5000000000,216028,522937,3902832,478639,986747,256891,1249312]⟩,⟨[Bfr57,Bfr1,Bfr15,Bfr28,Bfr3,Bfr4,Bfr6,Bfr18,Bfr61,Bfr102,Bfr116,Bfr117,Bfr118,Bfr41,Bfr11,Bfr119],[4,864112,358375000,123670392,33281048,80,39984655548,20000000000,80344884,29609660,48625500,151170576,(-48625500),33822283,1914556,1027564]⟩,⟨[Bfr57,Bfr1,Bfr38,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr61,Bfr116,Bfr118,Bfr120,Bfr121,Bfr122],[12,2592336,5743668,6307748,101465156,263238272,4706416,240,119953966644,60000000000,72933108,61825728,(-61825728),11873099,3082692,11085956]⟩,⟨[Bfr57,Bfr1,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr61,Bfr116,Bfr118,Bfr124,Bfr11,Bfr125],[20,4320560,3122276,161717956,453511728,15234664,400,199945449652,100000000000,22171912,99383268,91956924,(-91956924),17940839,9572780,5137820]⟩,⟨[Bfr57,Bfr1,Bfr38,Bfr15,Bfr28,Bfr58,Bfr4,Bfr6,Bfr18,Bfr61,Bfr102,Bfr116,Bfr118,Bfr126,Bfr127,Bfr128],[4,864112,1914556,258531856,73748820,84608480,80,39984655548,20000000000,282842892,46250184,65266024,(-149874504),25502021,1027564,219138532]⟩,⟨[Bfr57,Bfr1,Bfr38,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr59,Bfr118,Bfr129,Bfr126,Bfr127,Bfr26,Bfr130,Bfr13],[36,7777008,17231004,171142560,211432916,1021673276,153115156,720,46033356,(-46033356),60088332,12378659,9248076,232854300,199148512,180000000000]⟩,⟨[Bfr57,Bfr1,Bfr38,Bfr50,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr118,Bfr129,Bfr126,Bfr127,Bfr26,Bfr130,Bfr131],[4,864112,1914556,19015840,10533044,130532048,80,39984655548,20000000000,45923568,108753252,(-7130991),1027564,122531244,107191588,45923568]⟩,⟨[Bfr57,Bfr1,Bfr38,Bfr50,Bfr15,Bfr28,Bfr3,Bfr4,Bfr17,Bfr18,Bfr61,Bfr118,Bfr126,Bfr127,Bfr132,Bfr133],[4,864112,1914556,564484492,650128000,250531052,130532048,80,19992327774,7672226,674439036,(-345672576),58135033,1027564,545468652,345672576]⟩,⟨[Bfr57,Bfr1,Bfr50,Bfr28,Bfr2,Bfr4,Bfr6,Bfr18,Bfr148,Bfr118,Bfr149,Bfr129,Bfr150,Bfr11,Bfr40,Bfr26],[12,2592336,26468404,106171572,391596144,240,119953966644,60000000000,30579116,91737348,46033356,111876580,(-21392973),5743668,3082692,77288736]⟩,⟨[Bfr57,Bfr1,Bfr50,Bfr28,Bfr2,Bfr4,Bfr17,Bfr118,Bfr149,Bfr129,Bfr150,Bfr11,Bfr40,Bfr31,Bfr32,Bfr33],[12,2592336,57047520,75592456,391596144,240,60000000000,30579116,107191588,111876580,(-21392973),5743668,3082692,(-136765076),30579116,46033356]⟩,⟨[Bfr57,Bfr38,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr116,Bfr118,Bfr153,Bfr154,Bfr125,Bfr26,Bfr155],[20,9572780,3122276,161717956,453511728,15234664,400,199923277740,100000000000,91956924,(-91956924),(-103703828),(-4320560),5137820,22171912,17940839]⟩,⟨[Bfr57,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr116,Bfr118,Bfr153,Bfr154,Bfr125,Bfr26,Bfr156,Bfr11],[20,3122276,161717956,453511728,15234664,400,199923277740,100000000000,91956924,(-91956924),(-103703828),(-4320560),5137820,22171912,17940839,9572780]⟩,⟨[Bfr57,Bfr38,Bfr50,Bfr28,Bfr2,Bfr4,Bfr59,Bfr148,Bfr118,Bfr149,Bfr153,Bfr154,Bfr125,Bfr26,Bfr157,Bfr13],[12,5743668,11123952,121516024,391596144,240,15344452,45923568,122426252,15344452,109284244,(-2592336),3082692,169355448,21392973,60000000000]⟩,⟨[Bfr57,Bfr38,Bfr50,Bfr20,Bfr2,Bfr4,Bfr17,Bfr18,Bfr118,Bfr153,Bfr154,Bfr125,Bfr26,Bfr157,Bfr169,Bfr170],[4,1914556,19015840,10533044,130532048,80,19992327774,7672226,45923568,107889140,(-864112),1027564,122531244,7130991,45923568,107191588]⟩,⟨[Bfr57,Bfr38,Bfr50,Bfr2,Bfr4,Bfr17,Bfr18,Bfr118,Bfr153,Bfr154,Bfr125,Bfr26,Bfr157,Bfr171,Bfr172,Bfr173],[12,5743668,116840410,391596144,240,59976983322,23016678,30579116,109284244,(-2592336),3082692,351794166,21392973,91392022,15799566,76612472]⟩,⟨[Bfr57,Bfr38,Bfr50,Bfr20,Bfr58,Bfr4,Bfr17,Bfr18,Bfr148,Bfr118,Bfr153,Bfr154,Bfr125,Bfr26,Bfr157,Bfr174],[12,5743668,3451726,262407894,23016678,240,59976983322,23016678,53595794,137770704,109284244,(-2592336),3082692,367593732,21392973,391596144]⟩,⟨[Bfr57,Bfr38,Bfr50,Bfr28,Bfr2,Bfr4,Bfr17,Bfr18,Bfr148,Bfr118,Bfr153,Bfr154,Bfr125,Bfr26,Bfr189,Bfr196],[2,957278,6607986,3433280,65266024,40,9996163887,3836113,2899934,8699802,13820870,(-432056),513782,57832342,14261982,7672226]⟩,⟨[Bfr57,Bfr38,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr17,Bfr118,Bfr153,Bfr154,Bfr125,Bfr31,Bfr32,Bfr33,Bfr155],[20,9572780,95079200,161717956,545468652,107191588,400,100000000000,(-91956924),(-103703828),(-4320560),5137820,22171912,(-91956924),76722260,17940839]⟩,⟨[Bfr57,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr17,Bfr118,Bfr153,Bfr154,Bfr125,Bfr31,Bfr32,Bfr33,Bfr156,Bfr11],[20,95079200,161717956,545468652,107191588,400,100000000000,(-91956924),(-103703828),(-4320560),5137820,22171912,(-91956924),76722260,17940839,9572780]⟩,⟨[Bfr57,Bfr38,Bfr50,Bfr28,Bfr2,Bfr4,Bfr17,Bfr118,Bfr149,Bfr153,Bfr154,Bfr125,Bfr31,Bfr32,Bfr33,Bfr157],[12,5743668,57047520,75592456,391596144,240,60000000000,30579116,107191588,109284244,(-2592336),3082692,(-136765076),30579116,46033356,21392973]⟩,⟨[Bfr57,Bfr38,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr116,Bfr118,Bfr197,Bfr198,Bfr125,Bfr199],[60,28718340,9366828,485153868,1360535184,45703992,1200,599836348956,300000000000,66515736,275870772,(-275870772),(-306790924),4320560,15413460,53822517]⟩,⟨[Bfr57,Bfr50,Bfr15,Bfr28,Bfr2,Bfr3,Bfr4,Bfr59,Bfr116,Bfr118,Bfr197,Bfr198,Bfr125,Bfr200,Bfr11,Bfr13],[60,86089088,10206524,485153868,1437257444,122426252,1200,76722260,199148512,(-275870772),(-306790924),4320560,15413460,53822517,28718340,300000000000]⟩,⟨[Bfr57,Bfr2,Bfr3,Bfr4,Bfr17,Bfr18,Bfr116,Bfr118,Bfr197,Bfr198,Bfr125,Bfr200,Bfr11,Bfr26,Bfr171,Bfr203],[6,185505588,5507082,120,29988491661,11508339,2392701,21396651,67288364,432056,1541346,(-6746595),2871834,152197734,23789352,49920411]⟩,⟨[Bfr57,Bfr50,Bfr2,Bfr4,Bfr17,Bfr18,Bfr148,Bfr116,Bfr118,Bfr197,Bfr198,Bfr125,Bfr200,Bfr11,Bfr26,Bfr204],[12,155036858,299529432,240,59976983322,23016678,15234664,46033356,(-329364),(-12607260),864112,3082692,1623705,5743668,236546094,53085786]⟩,⟨[Bfr57,Bfr15,Bfr28,Bfr2,Bfr3,Bfr4,Bfr17,Bfr18,Bfr102,Bfr118,Bfr197,Bfr198,Bfr125,Bfr200,Bfr11,Bfr205],[12,979831632,209252448,161758728,229837416,240,59976983322,23016678,218823252,(-275870772),(-502751420),864112,3082692,93525735,5743668,275870772]⟩,⟨[Bfr57,Bfr50,Bfr28,Bfr2,Bfr4,Bfr17,Bfr118,Bfr149,Bfr197,Bfr198,Bfr125,Bfr200,Bfr11,Bfr31,Bfr32,Bfr33],[12,57047520,75592456,391596144,240,60000000000,30579116,107191588,110148356,864112,3082692,(-21392973),5743668,(-136765076),30579116,46033356]⟩]
private theorem Bfrk11:FQ.allOk 15 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr57,Bfr38,Bfr50,Bfr28,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr148,Bfr116,Bfr118,Bfr149,Bfr209,Bfr210,Bfr125],[6,2871834,10013468,47565162,158532750,5520624,120,59976983322,30000000000,2637943,15872349,(-7958520),12664953,1109638,1296168,1541346]⟩,⟨[Bfr214,Bfr38,Bfr215,Bfr50,Bfr28,Bfr51,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr53,Bfr54,Bfr55,Bfr56,Bfr216],[1,383907,2944,31098669,23404513,7813179,15384422,291353,20,9996401675,5000000000,138180,57765632,244161,30684654,26794976]⟩,⟨[Bfr214,Bfr1,Bfr38,Bfr215,Bfr50,Bfr20,Bfr51,Bfr2,Bfr4,Bfr6,Bfr18,Bfr52,Bfr55,Bfr203,Bfr96,Bfr217],[4,552720,1535628,11776,2821472,27955152,34748952,62703100,80,40083886400,20000000000,98279700,976644,14393300,14967424,291353]⟩,⟨[Bfr214,Bfr1,Bfr38,Bfr215,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr102,Bfr55,Bfr203,Bfr96,Bfr218],[4,552720,1535628,11776,48299648,51120116,11582984,80,40028792952,20000000000,43186252,8761512,976644,25976284,14967424,2604393]⟩,⟨[Bfr214,Bfr38,Bfr215,Bfr50,Bfr20,Bfr51,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr55,Bfr56,Bfr219,Bfr220],[1,383907,2944,4303693,3390463,7813179,15384422,291353,20,10019806188,5000000000,23404513,244161,3889678,(-4175680),(-138180)]⟩,⟨[Bfr214,Bfr38,Bfr215,Bfr50,Bfr20,Bfr51,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr55,Bfr56,Bfr206,Bfr207],[1,383907,2944,4303693,3390463,7813179,15384422,291353,20,10019806188,5000000000,23404513,244161,3889678,(-4129620),46060]⟩,⟨[Bfr214,Bfr38,Bfr215,Bfr50,Bfr20,Bfr51,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr55,Bfr56,Bfr221,Bfr210],[1,383907,2944,4303693,3390463,7813179,15384422,291353,20,10019806188,5000000000,23404513,244161,3889678,4037500,138180]⟩,⟨[Bfr214,Bfr38,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr53,Bfr54,Bfr39,Bfr44,Bfr224,Bfr56],[4,1535628,17214772,13561852,51120116,11582984,80,40037554464,20000000000,51947764,552720,37537864,325539,976644,11776,25976284]⟩,⟨[Bfr214,Bfr1,Bfr38,Bfr50,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr52,Bfr39,Bfr44,Bfr224,Bfr235,Bfr96,Bfr236],[4,552720,1535628,17214772,62704104,62703100,80,40083886400,20000000000,98279700,(-5465953),976644,11776,49142252,14967424,34748952]⟩,⟨[Bfr214,Bfr1,Bfr38,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr39,Bfr44,Bfr224,Bfr235,Bfr96,Bfr26],[4,552720,1535628,17214772,39538136,51120116,11582984,80,39985606700,20000000000,325539,976644,11776,25976284,14967424,51947764]⟩,⟨[Bfr214,Bfr1,Bfr38,Bfr50,Bfr20,Bfr2,Bfr4,Bfr17,Bfr39,Bfr44,Bfr224,Bfr96,Bfr240,Bfr31,Bfr33,Bfr241],[2,276360,767814,8607386,31352052,31351550,40,10000000000,3409805,488322,5888,7483712,7196650,49139850,7196650,24571126]⟩,⟨[Bfr214,Bfr38,Bfr215,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr53,Bfr64,Bfr39,Bfr44,Bfr65],[4,1535628,11776,17214772,39538136,51120116,11582984,80,40037554464,20000000000,51947764,552720,25976284,325539,976644,11561580]⟩,⟨[Bfr214,Bfr215,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr53,Bfr54,Bfr69,Bfr70,Bfr11,Bfr56],[4,11776,17214772,13561852,51120116,11582984,80,40037554464,20000000000,51947764,552720,37537864,2604393,976644,1535628,25976284]⟩,⟨[Bfr214,Bfr38,Bfr215,Bfr50,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr52,Bfr53,Bfr71,Bfr64,Bfr72,Bfr70,Bfr43],[4,1535628,11776,17193368,62639892,62681696,80,40083800784,20000000000,98194084,552720,21404,14414704,34663336,976644,8385183]⟩,⟨[Bfr214,Bfr38,Bfr215,Bfr50,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr52,Bfr53,Bfr71,Bfr64,Bfr72,Bfr73,Bfr40],[4,1535628,11776,17193368,62639892,62681696,80,40083800784,20000000000,98194084,552720,21404,14414704,34663336,5455251,976644]⟩,⟨[Bfr214,Bfr38,Bfr215,Bfr50,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr52,Bfr53,Bfr71,Bfr64,Bfr72,Bfr74,Bfr44],[4,1535628,11776,17193368,62639892,62681696,80,40083800784,20000000000,98194084,552720,21404,14414704,34663336,5455251,976644]⟩,⟨[Bfr214,Bfr1,Bfr20,Bfr16,Bfr249,Bfr2,Bfr4,Bfr6,Bfr18,Bfr213,Bfr79,Bfr96,Bfr97,Bfr250,Bfr87,Bfr26],[4,552720,10740380,3295559,5465953,62703100,80,40002821472,20000000000,17214772,651078,14967424,1535628,11776,976644,95675388]⟩,⟨[Bfr214,Bfr1,Bfr20,Bfr2,Bfr3,Bfr4,Bfr17,Bfr102,Bfr75,Bfr96,Bfr97,Bfr250,Bfr87,Bfr31,Bfr33,Bfr103],[1,138180,12074912,12780029,2895746,20,5000000000,2190378,325539,3741856,383907,2944,244161,10796563,3598325,6494071]⟩,⟨[Bfr214,Bfr1,Bfr38,Bfr215,Bfr14,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr96,Bfr120,Bfr121,Bfr123,Bfr26],[4,552720,1535628,11776,8761512,39538136,51120116,11582984,80,39985606700,20000000000,14967424,325539,976644,25976284,51947764]⟩,⟨[Bfr214,Bfr1,Bfr38,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr102,Bfr96,Bfr126,Bfr224,Bfr127,Bfr147],[4,552720,1535628,48299648,51120116,11582984,80,40028792952,20000000000,43186252,8761512,14967424,325539,11776,976644,25976284]⟩,⟨[Bfr214,Bfr1,Bfr38,Bfr215,Bfr50,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr52,Bfr149,Bfr151,Bfr96,Bfr44,Bfr152],[12,1658160,4606884,35328,31288664,83865456,188109300,240,120038228296,60000000000,81408196,53357726,10177826,85613576,2929932,16397859]⟩,⟨[Bfr214,Bfr38,Bfr215,Bfr50,Bfr20,Bfr2,Bfr4,Bfr17,Bfr18,Bfr219,Bfr220,Bfr125,Bfr157,Bfr26,Bfr170,Bfr278],[4,1535628,11776,17214772,62704104,62703100,80,19992803350,7196650,14414704,(-552720),976644,5465953,98279700,49142252,34748952]⟩,⟨[Bfr214,Bfr38,Bfr215,Bfr50,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr52,Bfr149,Bfr151,Bfr206,Bfr207,Bfr125,Bfr208],[12,4606884,35328,31288664,83865456,188109300,240,120038228296,60000000000,81408196,53357726,10177826,84508136,552720,2929932,16397859]⟩]
private theorem Bfrk12:FQ.allOk 15 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr57,Bfr1,Bfr50,Bfr28,Bfr58,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr59,Bfr61,Bfr75,Bfr11,Bfr76,Bfr77,Bfr78],[20,4320560,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,99383268,71763356,9572780,22989231,5137820,22989231]⟩,⟨[Bfr57,Bfr1,Bfr50,Bfr28,Bfr58,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr59,Bfr61,Bfr75,Bfr82,Bfr83,Bfr84,Bfr78],[20,4320560,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,99383268,71763356,22989231,9572780,5137820,22989231]⟩,⟨[Bfr57,Bfr1,Bfr50,Bfr28,Bfr58,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr59,Bfr61,Bfr75,Bfr86,Bfr83,Bfr87,Bfr78],[20,4320560,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,99383268,71763356,22989231,9572780,5137820,22989231]⟩,⟨[Bfr57,Bfr50,Bfr28,Bfr58,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr59,Bfr60,Bfr75,Bfr11,Bfr104,Bfr105,Bfr106,Bfr78],[20,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,4320560,71763356,1997009,7575771,103703828,5137820,22989231]⟩,⟨[Bfr57,Bfr38,Bfr28,Bfr2,Bfr4,Bfr17,Bfr18,Bfr102,Bfr148,Bfr118,Bfr153,Bfr154,Bfr125,Bfr26,Bfr188,Bfr189,Bfr190],[10,4786390,15681313,326330120,200,49980819435,19180565,139585155,33680235,120221270,145826610,(-2160280),2568910,151061642,3836113,224754430,3836113]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr51,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr60,Bfr61,Bfr55,Bfr63],[1,383907,2944,4303693,7280141,33823,11494744,4181031,20,10012026832,5000000000,3956123,3889678,138180,4175680,244161,3889678]⟩,⟨[Bfr222,Bfr38,Bfr50,Bfr15,Bfr58,Bfr3,Bfr4,Bfr6,Bfr18,Bfr60,Bfr61,Bfr39,Bfr44,Bfr225,Bfr63,Bfr226,Bfr174],[6,2303442,25822158,103394858,42146776,62703602,120,59978410050,30000000000,829080,62671496,(-307279),1464966,17664,42146776,93840602,31351048]⟩,⟨[Bfr222,Bfr38,Bfr50,Bfr58,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr60,Bfr61,Bfr39,Bfr44,Bfr225,Bfr63,Bfr26,Bfr176],[20,7678140,86073860,77928852,375362408,83891204,400,199928033500,100000000000,2763600,83784184,14615837,4883220,58880,77928852,155833684,145738112]⟩,⟨[Bfr222,Bfr38,Bfr50,Bfr20,Bfr58,Bfr2,Bfr4,Bfr6,Bfr18,Bfr60,Bfr39,Bfr44,Bfr225,Bfr63,Bfr227,Bfr26,Bfr228],[4,1535628,17214772,62704104,7207352,62703100,80,39985606700,20000000000,552720,5023123,976644,11776,7207352,21404,98279700,41956304]⟩,⟨[Bfr222,Bfr38,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr39,Bfr44,Bfr225,Bfr63,Bfr153,Bfr154],[20,7678140,86073860,145738112,229624296,83891204,400,200239724888,100000000000,77904832,77928852,14615837,4883220,58880,77928852,(-83784184),(-2763600)]⟩,⟨[Bfr222,Bfr38,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr39,Bfr44,Bfr225,Bfr63,Bfr197,Bfr198],[20,7678140,86073860,145738112,229624296,83891204,400,200239724888,100000000000,77904832,77928852,14615837,4883220,58880,77928852,(-82862984),921200]⟩,⟨[Bfr222,Bfr38,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr39,Bfr44,Bfr225,Bfr63,Bfr209,Bfr210],[20,7678140,86073860,145738112,229624296,83891204,400,200239724888,100000000000,77904832,77928852,14615837,4883220,58880,77928852,81020584,2763600]⟩,⟨[Bfr222,Bfr223,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr60,Bfr61,Bfr69,Bfr70,Bfr11,Bfr63],[20,58880,86073860,145738112,229624296,83891204,400,200239724888,100000000000,77904832,77928852,2763600,83784184,33823,4883220,7678140,77928852]⟩,⟨[Bfr244,Bfr1,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr54,Bfr79,Bfr11,Bfr245,Bfr80,Bfr77,Bfr81],[2,276360,8607386,6455387,25885597,5465953,40,20018777232,10000000000,25973882,18492572,325539,767814,5888,6494071,488322,6494071]⟩,⟨[Bfr244,Bfr1,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr54,Bfr79,Bfr85,Bfr83,Bfr225,Bfr84,Bfr81],[2,276360,8607386,6455387,25885597,5465953,40,20018777232,10000000000,25973882,18492572,325539,6494071,767814,5888,488322,6494071]⟩,⟨[Bfr244,Bfr1,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr54,Bfr79,Bfr88,Bfr83,Bfr248,Bfr87,Bfr81],[2,276360,8607386,6455387,25885597,5465953,40,20018777232,10000000000,25973882,18492572,325539,6494071,767814,5888,488322,6494071]⟩,⟨[Bfr244,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr53,Bfr79,Bfr107,Bfr108,Bfr251,Bfr65,Bfr109,Bfr81],[2,8607386,14966193,25885597,5465953,40,20001755620,10000000000,8952270,276360,325539,8510806,767814,5888,1747320,488322,2238668]⟩,⟨[Bfr222,Bfr1,Bfr223,Bfr50,Bfr15,Bfr3,Bfr4,Bfr6,Bfr18,Bfr61,Bfr102,Bfr116,Bfr117,Bfr118,Bfr41,Bfr11,Bfr119],[4,552720,11776,2820468,61041996,11305500,80,39985606700,20000000000,36430176,11304496,25698800,50565148,(-25698800),13036197,1535628,976644]⟩,⟨[Bfr222,Bfr1,Bfr38,Bfr223,Bfr20,Bfr2,Bfr4,Bfr17,Bfr102,Bfr118,Bfr129,Bfr120,Bfr121,Bfr123,Bfr31,Bfr32,Bfr33],[4,552720,1535628,11776,129380536,62703100,80,20000000000,66676432,34748952,84465328,(-5465953),976644,83891204,31603268,34748952,14393300]⟩,⟨[Bfr222,Bfr1,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr61,Bfr116,Bfr118,Bfr124,Bfr11,Bfr245,Bfr125],[20,2763600,8145008,145738112,151695444,5962352,400,200083867184,100000000000,155833684,81020584,77928852,(-77928852),14615837,7678140,58880,4883220]⟩,⟨[Bfr222,Bfr1,Bfr38,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr61,Bfr116,Bfr118,Bfr126,Bfr225,Bfr127,Bfr26],[20,2763600,7678140,8145008,145738112,151695444,5962352,400,199928033500,100000000000,81020584,77928852,(-77928852),14615837,58880,4883220,155833684]⟩,⟨[Bfr222,Bfr1,Bfr223,Bfr50,Bfr20,Bfr2,Bfr4,Bfr17,Bfr118,Bfr149,Bfr129,Bfr150,Bfr11,Bfr40,Bfr31,Bfr32,Bfr33],[12,1658160,35328,51644316,104221108,188109300,240,60000000000,20355652,83891204,85613576,(-16397859),4606884,2929932,(-40725716),20355652,43179900]⟩,⟨[Bfr222,Bfr1,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr4,Bfr17,Bfr118,Bfr149,Bfr129,Bfr74,Bfr42,Bfr31,Bfr32,Bfr33],[12,1658160,4606884,35328,51644316,104221108,188109300,240,60000000000,20355652,83891204,85613576,16397859,2929932,(-40725716),20355652,43179900]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr116,Bfr118,Bfr153,Bfr154,Bfr125,Bfr155],[20,7678140,58880,8145008,145738112,151695444,5962352,400,200083867184,100000000000,155833684,77928852,(-77928852),(-83784184),(-2763600),4883220,14615837]⟩,⟨[Bfr222,Bfr223,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr116,Bfr118,Bfr153,Bfr154,Bfr125,Bfr156,Bfr11],[20,58880,8145008,145738112,151695444,5962352,400,200083867184,100000000000,155833684,77928852,(-77928852),(-83784184),(-2763600),4883220,14615837,7678140]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr58,Bfr2,Bfr4,Bfr59,Bfr148,Bfr118,Bfr153,Bfr154,Bfr125,Bfr157,Bfr26,Bfr13],[12,4606884,35328,9698714,62275506,7196650,188109300,240,14393300,41945602,104246856,83955416,(-1658160),2929932,16397859,280445800,60000000000]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr2,Bfr4,Bfr17,Bfr18,Bfr118,Bfr153,Bfr154,Bfr125,Bfr157,Bfr26,Bfr171,Bfr172,Bfr263,Bfr170],[4,1535628,11776,62703100,80,19992803350,7196650,76841384,168097472,(-552720),976644,35199407,66927648,45489332,31352052,118933816,91234684]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr20,Bfr58,Bfr2,Bfr4,Bfr17,Bfr18,Bfr118,Bfr153,Bfr154,Bfr125,Bfr26,Bfr172,Bfr266,Bfr30],[2,767814,5888,17964192,6945290,31351550,40,9996401675,3598325,(-251360),6704632,(-276360),488322,42445920,6693930,10931906,4780474]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr4,Bfr17,Bfr18,Bfr148,Bfr118,Bfr153,Bfr154,Bfr125,Bfr26,Bfr266,Bfr275],[6,2303442,17664,12182938,53138496,94054650,120,29989205025,10794975,13639220,40917660,48900496,(-829080),1464966,147419550,32795718,21589950]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr14,Bfr2,Bfr4,Bfr17,Bfr18,Bfr102,Bfr148,Bfr118,Bfr153,Bfr154,Bfr125,Bfr157,Bfr26,Bfr205],[12,4606884,35328,52576792,188109300,240,59978410050,21589950,2494344,63535552,147426756,83955416,(-1658160),2929932,16397859,292344756,43179900]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr20,Bfr2,Bfr4,Bfr17,Bfr102,Bfr118,Bfr153,Bfr154,Bfr125,Bfr157,Bfr31,Bfr32,Bfr33,Bfr283],[4,1535628,11776,129380536,62703100,80,20000000000,66676432,34748952,83912608,(-552720),976644,5465953,31603268,34748952,14393300,83891204]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr116,Bfr118,Bfr197,Bfr198,Bfr125,Bfr199],[20,7678140,58880,8145008,145738112,151695444,5962352,400,200083867184,100000000000,155833684,77928852,(-77928852),(-82862984),921200,4883220,14615837]⟩]
private theorem Bfrk13:FQ.allOk 16 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr222,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr148,Bfr116,Bfr118,Bfr149,Bfr197,Bfr198,Bfr125,Bfr11,Bfr245,Bfr26,Bfr203],[4,27955152,40839288,80,39985606700,20000000000,3926653,10931906,848053,1105181,588438,184240,976644,1535628,11776,50131352,2356213]⟩,⟨[Bfr222,Bfr20,Bfr2,Bfr4,Bfr17,Bfr102,Bfr118,Bfr197,Bfr198,Bfr125,Bfr200,Bfr11,Bfr245,Bfr31,Bfr32,Bfr33,Bfr287],[4,129380536,62703100,80,20000000000,66676432,34748952,84096848,184240,976644,(-5465953),1535628,11776,31603268,34748952,14393300,83891204]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr118,Bfr209,Bfr210,Bfr125,Bfr288],[20,7678140,58880,86073860,145738112,229624296,83891204,400,200239724888,100000000000,77904832,77928852,(-77928852),81020584,2763600,4883220,14615837]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr58,Bfr2,Bfr4,Bfr6,Bfr18,Bfr148,Bfr116,Bfr118,Bfr210,Bfr125,Bfr289,Bfr26],[8,3071256,23552,2898577,52218701,3691603,82599412,160,79971213400,40000000000,10127573,21403394,5287722,1105440,1953288,230209,110945824]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr4,Bfr17,Bfr118,Bfr149,Bfr210,Bfr125,Bfr289,Bfr290,Bfr31,Bfr32,Bfr33],[4,1535628,11776,60021560,20471440,62703100,80,20000000000,(-7483712),42232664,552720,976644,5465953,42806788,(-70650956),(-7483712),14393300]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr102,Bfr118,Bfr210,Bfr125,Bfr289,Bfr291,Bfr292],[4,1535628,11776,87147872,62703100,80,40074410056,20000000000,66352220,7483712,24443768,(-7483712),552720,976644,5465953,41658540,42232664]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr118,Bfr210,Bfr125,Bfr293,Bfr294],[2,767814,5888,8607386,10522782,20936915,10414635,40,20007768372,10000000000,3739454,3741856,(-3741856),276360,488322,2474341,10127573]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr58,Bfr2,Bfr4,Bfr6,Bfr18,Bfr148,Bfr116,Bfr118,Bfr210,Bfr125,Bfr295,Bfr26],[8,3071256,23552,2898577,52218701,3691603,82599412,160,79971213400,40000000000,10127573,21403394,5287722,1105440,1953288,230209,110945824]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr4,Bfr17,Bfr118,Bfr149,Bfr210,Bfr125,Bfr295,Bfr296,Bfr31,Bfr32,Bfr33],[4,1535628,11776,60021560,20471440,62703100,80,20000000000,(-7483712),42232664,552720,976644,5465953,42806788,(-70650956),(-7483712),14393300]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr118,Bfr210,Bfr125,Bfr297,Bfr298],[12,4606884,35328,11134024,103646984,145876636,42232664,240,120127630816,60000000000,103457308,22451136,(-22451136),1658160,2929932,40510292,4718473]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr58,Bfr2,Bfr4,Bfr6,Bfr18,Bfr148,Bfr116,Bfr118,Bfr210,Bfr125,Bfr299,Bfr26],[8,3071256,23552,2898577,52218701,3691603,82599412,160,79971213400,40000000000,10127573,21403394,5287722,1105440,1953288,230209,110945824]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr4,Bfr17,Bfr118,Bfr149,Bfr210,Bfr125,Bfr299,Bfr300,Bfr31,Bfr32,Bfr33],[4,1535628,11776,60021560,20471440,62703100,80,20000000000,(-7483712),42232664,552720,976644,5465953,42806788,(-70650956),(-7483712),14393300]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr118,Bfr210,Bfr125,Bfr301,Bfr302],[12,4606884,35328,11134024,103646984,145876636,42232664,240,120127630816,60000000000,103457308,22451136,(-22451136),1658160,2929932,40510292,4718473]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr116,Bfr118,Bfr149,Bfr210,Bfr125,Bfr303,Bfr304],[16,6142512,47104,68849480,117211238,185552074,5390630,320,159942426800,80000000000,29934848,(-29934848),62954222,2210880,3906576,4201073,29925240]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr118,Bfr210,Bfr125,Bfr305,Bfr306],[12,4606884,35328,11134024,103646984,145876636,42232664,240,120127630816,60000000000,103457308,22451136,(-22451136),1658160,2929932,40510292,4718473]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr116,Bfr118,Bfr149,Bfr210,Bfr125,Bfr307,Bfr308],[16,6142512,47104,68849480,117211238,185552074,5390630,320,159942426800,80000000000,29934848,(-29934848),62954222,2210880,3906576,4201073,29925240]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr118,Bfr210,Bfr125,Bfr309,Bfr310],[12,4606884,35328,11134024,103646984,145876636,42232664,240,120127630816,60000000000,103457308,22451136,(-22451136),1658160,2929932,40510292,4718473]⟩,⟨[Bfr222,Bfr38,Bfr223,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr60,Bfr118,Bfr149,Bfr125,Bfr311],[8,3071256,23552,34429544,62484454,104417346,20988854,160,80028862608,40000000000,14405096,14414704,1105440,(-14414704),20946046,1953288,437479]⟩]
private theorem Bfrk14:FQ.allOk 16 Bfrc14=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc15:List FQ.C:=[⟨[Bfr242,Bfr1,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr61,Bfr79,Bfr11,Bfr243,Bfr76,Bfr77,Bfr78],[20,2763600,86073860,116506438,258855970,54659530,400,200239724888,100000000000,77904832,77928852,81020584,29231674,7678140,58880,19482213,4883220,19482213]⟩,⟨[Bfr242,Bfr1,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr61,Bfr79,Bfr82,Bfr83,Bfr246,Bfr84,Bfr78],[20,2763600,86073860,116506438,258855970,54659530,400,200239724888,100000000000,77904832,77928852,81020584,29231674,19482213,7678140,58880,4883220,19482213]⟩,⟨[Bfr242,Bfr1,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr61,Bfr79,Bfr86,Bfr83,Bfr247,Bfr87,Bfr78],[20,2763600,86073860,116506438,258855970,54659530,400,200239724888,100000000000,77904832,77928852,81020584,29231674,19482213,7678140,58880,4883220,19482213]⟩,⟨[Bfr242,Bfr50,Bfr20,Bfr2,Bfr3,Bfr4,Bfr6,Bfr18,Bfr52,Bfr59,Bfr60,Bfr75,Bfr11,Bfr243,Bfr104,Bfr105,Bfr106,Bfr78],[20,86073860,145738112,229624296,83891204,400,200239724888,100000000000,77904832,77928852,2763600,58463348,2845587,58880,4832553,83784184,4883220,19482213]⟩,⟨[Bfr252,Bfr1,Bfr38,Bfr253,Bfr50,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr254,Bfr255,Bfr248,Bfr116,Bfr256,Bfr120,Bfr121,Bfr122],[8,1105440,3071256,23552,63206536,27128508,27126500,160,79971213400,40000000000,28781796,28781796,125908444,49139850,(-77921646),13638019,1953288,77916842]⟩,⟨[Bfr252,Bfr1,Bfr253,Bfr50,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr254,Bfr255,Bfr257,Bfr256,Bfr258,Bfr150,Bfr11,Bfr40,Bfr26],[12,1658160,35328,9698714,62275506,188109300,240,119956820100,60000000000,21589950,21589950,41945602,104246856,85613576,(-16397859),4606884,2929932,294839100]⟩,⟨[Bfr252,Bfr1,Bfr38,Bfr253,Bfr50,Bfr20,Bfr2,Bfr4,Bfr6,Bfr18,Bfr254,Bfr255,Bfr257,Bfr256,Bfr258,Bfr74,Bfr42,Bfr26],[12,1658160,4606884,35328,9698714,62275506,188109300,240,119956820100,60000000000,21589950,21589950,41945602,104246856,85613576,16397859,2929932,294839100]⟩,⟨[Bfr252,Bfr38,Bfr253,Bfr20,Bfr2,Bfr4,Bfr17,Bfr18,Bfr254,Bfr255,Bfr256,Bfr149,Bfr264,Bfr265,Bfr125,Bfr26,Bfr266,Bfr29],[2,767814,5888,24658122,31351550,40,9996401675,3598325,251360,251360,(-251360),6693930,6704632,(-276360),488322,22364130,10931906,8607386]⟩]
private theorem Bfrk15:FQ.allOk 17 Bfrc15=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stG32range0x64:Rules53 .g 32 ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 0 ζ h.q.hc h.bi h.so h.cz re un ez ezr erz z0x0 z0x1 z0x3 d0x0
   ·rcases step53 r (0) with d1x0|d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 2 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 re un ezr z0x0 z0x1 z0x3 d1x0 d2x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 0 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ay ez erz z0x0 z0x1 z0x3 d0x1 d1x0 d2x0 d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 3 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut z0x0 z0x1 z0x3 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 4 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d1x0 d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 2 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 1 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 3 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 2 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 4 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm gr z0x0 z0x1 d0x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 5 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm gr her z0x0 z0x2 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 6 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 7 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hs hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 2 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 k (-1) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 0 h.q.hv.1 h.q.hs re ie hk d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 9 ζ h.q.hc h.bi h.so h.cz re un ut hk hs g0x0 wax0 wax2 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hk g0x0 wax0 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 11 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 3 ζ h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hk hL lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 6 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz re un ut cm hk rv lmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 7 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut hg la high.eq wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 12 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv ie g0x0 wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (22) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.cz un ut hg ie la high.eq wax0 wax2 d2x0
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz av high.eq g0x0 wax0 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut high.eq g0x0 wax0 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut hg high.eq wax0 wax2 d0x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 0 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d0x0 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 h.q.he.2 hg high.eq wax0 d0x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 13 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv ie g0x0 wax0 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 16 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut la high.eq g0x0 g0x1 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 17 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut la high.eq g0x0 g0x1 y d0x0 d1x0 d1x1
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 18 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz av lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0
      ·rcases step53 a (0) with d4x0|d4x0
       ·rcases step53 r (42) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.ha high.eq g0x0 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 19 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 20 ζ h.q.hL h.q.he.2 h.bi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d1x0 d2x1 d2x2 d4x0
     ·rcases step53 b (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 21 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d0x0 d2x1 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 k (44) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 3 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 d1x0 d4x0
       ·rcases step53 p (70) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 4 ζ h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 g0x1 y d0x0 d2x3 d4x0 d5x0
        ·rcases step53 r (43) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 0 h.q.hv.1 h.q.hv.2 ya ie lm g0x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 22 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d0x0 d4x0 d6x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 k (44) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 3 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 d1x0 d4x0
       ·rcases step53 p (70) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 4 ζ h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 g0x1 y d0x0 d2x3 d4x0 d5x0
        ·rcases step53 r (43) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 0 h.q.hv.1 h.q.hv.2 ya ie lm g0x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 22 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d0x0 d4x0 d6x0
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 23 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 24 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 25 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 26 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv la high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 27 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz av la high.eq g0x0 g0x1 y d0x0 d0x1 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 28 ζ h.bi h.so h.cz h.pay.pole.1 ut la high.eq g0x0 g0x1 y d0x0 d0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 29 ζ h.q.he.2 h.bi h.cz h.pay.pole.1 ut lm la high.eq g0x0 g0x1 y d0x0 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 30 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ie high.eq g0x0 g0x1 y d0x0 d0x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 30 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ie high.eq g0x0 g0x1 y d0x0 d0x1 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 31 ζ h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 16 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 0 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y
theorem stG32high0x64:Rules53 .g 32 ⟨31351801,15676026,-24569925,5465953,6819610,-12284962,-3221285,0,138180,7981269,0,5000000000,-3741856,20,383907,2944,244161⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 17 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut ue ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut ue ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut cm hg z0x1 d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases splitMultiple53 hb0 (by decide) (-9) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz un ut uv z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie z0x1 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv z0x1 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv z0x1 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv z0x1 d0x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv av cm hg z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 7 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x0 z0x1 d0x0 d1x0
    ·rcases step53 r (36) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (14) with d4x0|d4x0
       ·rcases step53 b (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 6 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.so h.cz un ut cm hg z0x0 z0x1 d0x0 d1x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 7 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.so h.cz un ut cm hg z0x0 z0x1 d0x0 d1x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz un ut cm z0x0 z0x1 d0x0 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 hg z0x0 d1x0 d2x0 d3x1 d3x3
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases step53 w (28) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv z0x0 z0x1 d0x0 d2x0 d3x0 d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut z0x0 z0x1 d0x0 d2x0 d3x0 d5x0
        ·rcases step53 k (16) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 d4x0 d5x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d3x0 d4x0 d5x0 d5x5 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 9 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 d0x0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 10 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 d0x0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 11 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 d0x0 d1x0 d3x0 d3x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm gr z0x0 z0x1 d0x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 z0x0 d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 12 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x0 z0x2 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 12 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hg z0x0 z0x2 d0x1 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 16 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.cz un ut ue hs g0x0 wax0 wax1 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 17 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 3 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hk hL hX lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 16 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 17 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn ya hg la high.eq wax0 wax1 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut g0x0 wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x0 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut hg la high.eq wax0 wax1 wax2 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 h.q.he.2 hg high.eq wax0 d0x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 19 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv ie g0x0 wax0 wax1 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn ya lm high.eq g0x0 wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn ya lm high.eq g0x0 wax0 y7 d0x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x5
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 23 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 24 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 25 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz av lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0
     ·rcases step53 k (45) with d3x0|d3x0
      ·rcases step53 r (42) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 1 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 26 ζ h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d1x0 d2x1 d2x2 d3x0 d4x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 7 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut yn ya high.eq high.w2 g0x0 g0x1 y d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 27 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d1x0 d2x2 d3x0 d4x0
     ·rcases step53 k (45) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 4 h.q.he.2 lm high.eq g0x0 d0x0 d1x0 d2x1 d3x0
      ·rcases step53 p (32) with d4x0|d4x0
       ·rcases step53 w (85) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 1 h.q.he.2 high.eq g0x0 d0x0 d1x0 d2x2 d2x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d1x0 d3x0 d5x0
       ·rcases step53 r (42) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 2 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d2x1 d5x0
        ·rcases step53 w (85) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 21 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut g0x0 g0x1 y d0x0 d1x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d1x0 d3x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 29 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 29 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x1
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d1x4 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 3 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 30 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x5 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 4 h.q.he.2 h.q.hi high.w2 d1x0 d1x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 5 ie high.w2 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 5 ie high.w2 d1x0 d1x1 d2x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv la high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 0 ζ h.q.hi h.bi h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y d0x1 d0x2 d1x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (32) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 4 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 1 ζ h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk12 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases splitMultiple53 hb0 (by decide) (21) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x0 g0x1 y d0x0
   ·rcases splitGap53 h.q.hp (by decide) (44) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz un ut lm la high.eq g0x1 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x1 y d0x0 d1x0 d2x0 d2x1 d2x5
    ·rcases splitMultiple53 hb0 (by decide) (22) with d2x0|d2x0
     ·rcases step53 w (176) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 5 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv av ie high.eq g0x1 y d0x0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x1 y d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (46) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz un ut lm la high.eq g0x1 y d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x1 y d2x0 d3x0 d4x0 d4x1 d4x5
      ·rcases splitMultiple53 hb0 (by decide) (23) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x1 y d3x0 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (48) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz un ut lm la high.eq g0x1 y d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x1 y d4x0 d5x0 d6x0 d6x1 d6x5
        ·rcases splitMultiple53 hb0 (by decide) (24) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x1 y d5x0 d6x0
         ·rcases splitGap53 h.q.hp (by decide) (50) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut la high.eq high.w2 g0x1 y d6x0 d7x0
          ·rcases splitMultiple53 hb0 (by decide) (25) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x1 y d7x0 d8x0
           ·rcases splitGap53 h.q.hp (by decide) (52) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut la high.eq high.w2 g0x1 y d8x0 d9x0
            ·rcases splitMultiple53 hb0 (by decide) (26) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x1 y d9x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk14 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm high.eq high.w2 y d10x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStationaryG32Bound64
