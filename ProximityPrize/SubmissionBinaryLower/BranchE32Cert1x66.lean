import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 224498208 (.sub (.v 0) (.v 1))) (.mul 107239096 (.v 1))) (.mul (-115101627) (.v 2))) (.mul 56126839 (.v 3))) (.mul 36880999 (.sub (.v 4) (.v 5)))) (.mul (-64544320) (.v 6))) (.mul (-54025440) (.sub (.v 7) (.v 5)))) (.mul 1456666 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 15043643 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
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
private noncomputable def fr31:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fr32:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 224498208 (.sub (.v 0) (.v 1))) (.mul 107239096 (.v 1))) (.mul (-115101627) (.v 2))) (.mul 56126839 (.v 3))) (.mul 36880999 (.sub (.v 4) (.v 5)))) (.mul (-64544320) (.v 6))) (.mul (-54025440) (.sub (.v 7) (.v 5)))) (.mul 1456666 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 15043643 (.v 11))) (.mul 75076288 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr33:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr34:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def fr35:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr36:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr37:FQ.R:=.le (.sub (.v 12) (.k 32)) (.v 11)
private noncomputable def fr38:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr39:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr40:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def fr41:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 1))
private noncomputable def fr42:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr43:FQ.R:=.le (.v 7) (.k 38)
private noncomputable def fr44:FQ.R:=.le (.mul 32 (.add (.k 1) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr45:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 2))
private noncomputable def fr46:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 7)
private noncomputable def fr47:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr48:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr49:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr50:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 32 (.k 2))
private noncomputable def fr51:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 6)
private noncomputable def fr52:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr53:FQ.R:=.eq (.v 8) (.k 32)
private noncomputable def fr54:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr55:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr56:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 12))
private noncomputable def fr57:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr58:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 2)
private noncomputable def fr59:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr60:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def fr61:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr62:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr63:FQ.R:=.eq (.v 12) (.mul 2 (.k 32))
private noncomputable def fr64:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fr65:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr66:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr67:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr68:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 32 (.k 2))
private noncomputable def fr69:FQ.R:=.eq (.v 7) (.mul 3 (.k 32))
private noncomputable def fr70:FQ.R:=.le (.mul 4 (.k 32)) (.v 7)
private noncomputable def fr71:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr72:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr73:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr74:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fr75:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr76:FQ.R:=.le (.v 3) (.k 19)
private noncomputable def fr77:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 13))
private noncomputable def fr78:FQ.R:=.le (.add (.k 19) (.k 1)) (.v 3)
private noncomputable def fr79:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr80:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr81:FQ.R:=.le (.mul 2 (.add (.k 13) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr82:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr83:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr84:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr85:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr86:FQ.R:=.eq (.v 12) (.k 32)
private noncomputable def fr87:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr88:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr90:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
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
private noncomputable def fr106:FQ.R:=.le (.v 8) (.mul 4 (.k 0))
private noncomputable def fr107:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr108:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr109:FQ.R:=.le (.v 5) (.mul 4 (.k 0))
private noncomputable def fr110:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fr111:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 0)
private noncomputable def fr112:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr113:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def fr114:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def fr115:FQ.R:=.le (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5))
private noncomputable def fr116:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 11))
private noncomputable def fr117:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr118:FQ.R:=.le (.v 0) (.mul 4 (.k 0))
private noncomputable def fr119:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 8)
private noncomputable def fr120:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr121:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr122:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr123:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr124:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def fr125:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr126:FQ.R:=.le (.v 2) (.k 26)
private noncomputable def fr127:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 13))
private noncomputable def fr128:FQ.R:=.le (.v 8) (.k 3)
private noncomputable def fr129:FQ.R:=.le (.v 13) (.k 53)
private noncomputable def fr130:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def fr131:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr132:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr133:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 0)
private noncomputable def fr134:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 1))
private noncomputable def fr135:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 4)
private noncomputable def fr136:FQ.R:=.le (.v 2) (.k 23)
private noncomputable def fr137:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr138:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 0)
private noncomputable def fr139:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 11))
private noncomputable def fr140:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 7 (.v 0))) (.mul 2 (.v 10)))
private noncomputable def fr141:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 4)
private noncomputable def fr142:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr143:FQ.R:=.le (.v 5) (.mul 4 (.k 1))
private noncomputable def fr144:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 8)
private noncomputable def fr145:FQ.R:=.le (.v 3) (.k 26)
private noncomputable def fr146:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr147:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr148:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 4)))
private noncomputable def fr149:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def fr150:FQ.R:=.eq (.v 5) (.k 32)
private noncomputable def fr151:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr152:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def fr153:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr154:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr155:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr156:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr157:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 7 (.v 0))) (.mul 2 (.v 6)))
private noncomputable def fr158:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr159:FQ.R:=.le (.v 2) (.k 27)
private noncomputable def fr160:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 3)
private noncomputable def fr161:FQ.R:=.le (.v 3) (.mul 4 (.k 1))
private noncomputable def fr162:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 0)
private noncomputable def fr163:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 3))
private noncomputable def fr164:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr165:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr166:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 5)
private noncomputable def fr167:FQ.R:=.le (.v 2) (.k 25)
private noncomputable def fr168:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr169:FQ.R:=.le (.add (.k 25) (.k 1)) (.v 4)
private noncomputable def fr170:FQ.R:=.le (.v 8) (.mul 4 (.k 2))
private noncomputable def fr171:FQ.R:=.le (.add (.mul 4 (.k 2)) (.k 4)) (.v 0)
private noncomputable def fr172:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 5))
private noncomputable def fr173:FQ.R:=.le (.add (.mul 4 (.k 2)) (.k 4)) (.v 8)
private noncomputable def fr174:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr175:FQ.R:=.le (.v 3) (.k 27)
private noncomputable def fr176:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 7))
private noncomputable def fr177:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr178:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr179:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr180:FQ.R:=.eq (.v 12) (.mul 3 (.k 32))
private noncomputable def fr181:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def fr182:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def fr183:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 164165031 (.sub (.v 0) (.v 1))) (.mul 107239096 (.v 1))) (.mul (-132001973) (.v 2))) (.mul 56126839 (.v 3))) (.mul 36880999 (.sub (.v 4) (.v 5)))) (.mul (-64544320) (.v 6))) (.mul (-54025440) (.sub (.v 7) (.v 5)))) (.mul 1456666 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 15043643 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr184:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 164165031 (.sub (.v 0) (.v 1))) (.mul 107239096 (.v 1))) (.mul (-132001973) (.v 2))) (.mul 56126839 (.v 3))) (.mul 36880999 (.sub (.v 4) (.v 5)))) (.mul (-64544320) (.v 6))) (.mul (-54025440) (.sub (.v 7) (.v 5)))) (.mul 1456666 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 15043643 (.v 11))) (.mul 75076288 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr185:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr186:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 228331811 (.sub (.v 0) (.v 1))) (.mul 109155732 (.v 1))) (.mul (-136448701) (.v 2))) (.mul 56819618 (.v 3))) (.mul 37708716 (.sub (.v 4) (.v 5)))) (.mul (-66580389) (.v 6))) (.mul (-54969961) (.sub (.v 7) (.v 5)))) (.mul 1643961 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 15412189 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr187:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr188:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 228331811 (.sub (.v 0) (.v 1))) (.mul 109155732 (.v 1))) (.mul (-136448701) (.v 2))) (.mul 56819618 (.v 3))) (.mul 37708716 (.sub (.v 4) (.v 5)))) (.mul (-66580389) (.v 6))) (.mul (-54969961) (.sub (.v 7) (.v 5)))) (.mul 1643961 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 15412189 (.v 11))) (.mul 80554161 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr72,fr80],[1,1]⟩,⟨[fr110,fr111],[1,1]⟩,⟨[fr112,fr72],[1,1]⟩,⟨[fr72,fr118],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr71,fr72,fr73],[1,1,1]⟩,⟨[fr71,fr133,fr134],[1,1,1]⟩,⟨[fr137,fr138,fr139],[1,1,1]⟩,⟨[fr71,fr111,fr134],[1,1,1]⟩,⟨[fr71,fr134,fr111],[1,1,1]⟩,⟨[fr71,fr162,fr163],[1,1,1]⟩,⟨[fr71,fr171,fr172],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr13,fr95,fr131,fr79],[2,1,1,3]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr57,fr58,fr59,fr60,fr61,fr62],[1,1,1,2,1,1]⟩,⟨[fr3,fr57,fr60,fr151,fr153,fr161],[4,1,2,1,3,2]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr59,fr33,fr93,fr94,fr95,fr96,fr97],[19,6,8,2,3,3,12]⟩,⟨[fr59,fr93,fr94,fr95,fr96,fr135,fr136],[7,8,2,3,3,6,12]⟩,⟨[fr59,fr93,fr94,fr95,fr96,fr141,fr116],[19,8,2,3,3,6,12]⟩,⟨[fr3,fr148,fr149,fr150,fr151,fr152,fr153],[4,2,1,2,1,2,3]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr13,fr98,fr99,fr95,fr100,fr96,fr101,fr102],[8,3,6,4,6,1,3,9]⟩,⟨[fr3,fr103,fr104,fr98,fr100,fr105],[3,3,1,2,1,2]⟩,⟨[fr3,fr103,fr104,fr98,fr109,fr105],[3,3,1,2,1,2]⟩,⟨[fr3,fr113,fr103,fr98,fr114,fr115,fr105,fr116],[12,2,8,(-1),2,4,3,3]⟩,⟨[fr13,fr98,fr99,fr95,fr101,fr96,fr142,fr143],[8,3,6,4,3,1,9,6]⟩,⟨[fr3,fr164,fr113,fr103,fr98,fr165,fr166,fr167],[5,3,6,2,(-5),1,5,9]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr2,fr55,fr28,fr3,fr65,fr66,fr67,fr68,fr69],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[fr2,fr55,fr28,fr3,fr65,fr66,fr67,fr68,fr70],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[fr120,fr121,fr122,fr123,fr124,fr95,fr125,fr126],[7,2,6,3,4,3,3,6]⟩,⟨[fr3,fr154,fr123,fr124,fr155,fr156,fr157,fr158,fr159],[14,14,5,8,4,2,2,12,10]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr2,fr3,fr47,fr48,fr49,fr50,fr51,fr52,fr53,fr54],[7,1,1,3,2,1,5,2,4,3]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12],[1,15043643,70914049,11318576,114345929,14231759,14231109,325,1456341,64544320,1456341,(-27663321),5002913332]⟩,⟨[fr0,fr1,fr13,fr2,fr4,fr14,fr6,fr7,fr15,fr16,fr11,fr17],[1,15043643,78775578,13987013,117259112,5002913332,143319749,1456666,64544320,28463518,(-27663321),110152279]⟩,⟨[fr0,fr1,fr2,fr5,fr14,fr6,fr8,fr18,fr9,fr11,fr19,fr20,fr21],[1,15043643,713170685,117259112,5002913332,14231109,1456666,204598040,77318912,176934719,1456666,320400635,217372632]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr9,fr19,fr23],[2,30087286,55326642,89412188,54670471,231605190,57583505,10005826664,28462218,2913332,44640711,2913332,29121287]⟩,⟨[fr0,fr1,fr2,fr4,fr5,fr14,fr6,fr8,fr9,fr10,fr11,fr24,fr25],[3,45130929,167467843,320400635,31376701,15008739996,42693327,10028311,193632960,32665463,(-82989963),22637152,5658313]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr26,fr11,fr24,fr27],[5,75218215,322721600,237132333,129875246,513010689,203160117,25014566660,71155545,58718956,184404995,58718956,66002286]⟩,⟨[fr0,fr1,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr8,fr9,fr10,fr30],[2,30087286,2600,141828098,22635852,228691858,28462218,20040115546,10005826664,2913332,129091240,2913332,27664621]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr16,fr31],[6,90261858,387265920,190608470,85387548,568637662,220304558,60120346638,30017479992,8739996,117437912,110642997]⟩,⟨[fr183,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12],[1,15043643,54013703,11318576,54012752,14231759,14231109,325,1456341,64544320,1456341,(-27663321),5002913332]⟩,⟨[fr183,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr15,fr16,fr11,fr17],[2,30087286,2913333,160464489,113851870,10005826664,292466164,2913332,132001973,54013703,(-58239975),220304558]⟩,⟨[fr183,fr1,fr2,fr5,fr14,fr6,fr8,fr18,fr9,fr11,fr19,fr20,fr21],[1,15043643,334271277,56925935,5002913332,14231109,1456666,83931686,77318912,56268365,1456666,139401104,96706278]⟩,⟨[fr183,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr9,fr19,fr23],[2,30087286,55326642,55611496,54670471,110938836,57583505,10005826664,28462218,2913332,44640711,2913332,29121287]⟩,⟨[fr183,fr1,fr2,fr4,fr5,fr14,fr6,fr8,fr9,fr10,fr11,fr24,fr25],[3,45130929,116766805,139401104,31376701,15008739996,42693327,10028311,193632960,32665463,(-82989963),22637152,5658313]⟩,⟨[fr183,fr1,fr22,fr13,fr2,fr4,fr5,fr14,fr6,fr26,fr11,fr24,fr27],[5,75218215,322721600,129875246,152630603,81469558,203160117,25014566660,71155545,58718956,184404995,58718956,66002286]⟩,⟨[fr183,fr1,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr8,fr9,fr10,fr30],[2,30087286,2600,108027406,22635852,108025504,28462218,20040115546,10005826664,2913332,129091240,2913332,27664621]⟩,⟨[fr183,fr1,fr22,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr16,fr31],[6,90261858,387265920,89206394,85387548,206638600,220304558,60120346638,30017479992,8739996,117437912,110642997]⟩,⟨[fr186,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12],[4,61648756,210431868,45360502,466168928,55895890,55893292,1299,6574545,266321556,6574545,(-115486692),20013151688]⟩,⟨[fr186,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr15,fr16,fr11,fr17],[2,30824378,3287923,165703497,238352158,10006575844,300844048,3287922,136448701,52607967,(-61031269),223579158]⟩,⟨[fr186,fr1,fr2,fr5,fr14,fr6,fr8,fr18,fr9,fr11,fr19,fr20,fr21],[1,15412189,708143519,119176079,5003287922,13973323,1643961,208760252,79563826,179888579,1643961,326946445,221743689]⟩,⟨[fr186,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr9,fr19,fr23],[2,30824378,57743346,50757912,56483807,236372386,58463579,10006575844,27946646,3287922,44900499,3287922,30516933]⟩,⟨[fr186,fr1,fr2,fr4,fr5,fr14,fr6,fr8,fr9,fr10,fr11,fr24,fr25],[6,92473134,224926798,653892890,61163584,30019727532,83839938,21201943,399482334,66562445,(-173230038),45360502,11338177]⟩,⟨[fr186,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr26,fr11,fr24,fr27],[5,77060945,332901945,143028147,133142834,522705316,206317913,25016439610,69866615,60005844,188543580,60005844,68225649]⟩,⟨[fr186,fr1,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr8,fr9,fr10,fr30],[1,15412189,1299,52607967,11339476,116542232,13973323,10020549167,5003287922,1643961,66581688,1643961,14436486]⟩,⟨[fr186,fr1,fr22,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr187,fr31],[1,15412189,66580389,52607967,14627398,116542232,17261245,10020549167,5003287922,1643961,60005844,18854358]⟩]
private theorem frk8:FQ.allOk 12 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr32,fr1,fr28,fr13,fr33,fr4,fr5,fr6,fr29,fr7,fr34,fr35,fr36],[2,30087286,15368038,55996371,21837957,178391385,56126839,20040115546,10005826664,2913332,100,5695898,51924041]⟩,⟨[fr32,fr22,fr2,fr5,fr6,fr29,fr7,fr37,fr34,fr35,fr38,fr39,fr40,fr41],[2,33264978,561969214,101031996,20040115546,10005826664,2913332,30087286,163573614,121072028,66743114,216277658,(-66743114),111648271]⟩,⟨[fr32,fr13,fr4,fr5,fr6,fr29,fr42,fr7,fr37,fr34,fr35,fr40,fr43,fr44],[2,212418486,222956403,11561821,20528791648,10005826664,162892034,2913332,30087286,355871454,21063936,(-162892034),348511129,44565018]⟩,⟨[fr32,fr28,fr2,fr3,fr4,fr5,fr6,fr8,fr37,fr34,fr40,fr45,fr46,fr12],[2,21063936,147654762,25549184,165602904,94464504,28462218,2913332,30087286,24260722,2913332,38337665,66002286,10005826664]⟩,⟨[fr32,fr1,fr22,fr2,fr55,fr6,fr29,fr7,fr34,fr38,fr40,fr45,fr46,fr56],[2,30087286,27438612,258873226,20040032,20040115546,10005826664,2913332,234518324,117259112,(-117259112),61132273,14213666,165761660]⟩,⟨[fr32,fr22,fr2,fr5,fr6,fr29,fr7,fr35,fr38,fr39,fr40,fr45,fr63,fr64],[2,33264978,561969214,101031996,20040115546,10005826664,2913332,121072028,66743114,216277658,(-66743114),111648271,(-163573614),(-30087286)]⟩,⟨[fr32,fr2,fr4,fr5,fr14,fr6,fr37,fr34,fr35,fr40,fr45,fr74,fr75,fr76],[4,523889876,233494320,235542128,20011653328,56924436,60174572,227139136,42127872,(-83482182),32020907,83482182,5826664,182535086]⟩,⟨[fr32,fr22,fr13,fr4,fr14,fr6,fr37,fr34,fr45,fr75,fr77,fr78,fr79],[1,6612473,107239096,117259112,5002913332,14231109,15043643,15043693,27012720,1456666,17144441,110152279,115101627]⟩,⟨[fr32,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr37,fr40,fr45,fr81,fr25],[6,255848185,130433698,232912846,731206653,205260865,30017479992,85386654,45131079,90261858,45131079,36880348,192656377,36391083]⟩,⟨[fr32,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr37,fr34,fr45,fr81,fr27],[6,180629720,190608470,202825460,686075574,220304558,30017479992,85386654,90261858,90262158,51924041,117437912,8739996]⟩,⟨[fr32,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr37,fr34,fr40,fr45,fr82],[2,242945208,279659334,157553756,231605190,160466790,10005826664,28462218,2913332,30087286,288269866,(-129091240),104339951,132004572]⟩,⟨[fr32,fr1,fr28,fr4,fr6,fr8,fr35,fr83,fr40,fr84,fr85,fr86,fr79,fr12],[2,30087286,100102050,234518224,28462218,2913332,2913034,25026712,77993468,28462218,56126839,169728860,227290220,10005826664]⟩,⟨[fr32,fr1,fr28,fr13,fr4,fr6,fr7,fr83,fr40,fr85,fr86,fr79,fr87,fr12],[2,30087286,88783975,11318075,234518224,28462218,2913332,67720039,220304558,56126839,169728860,230203254,17144441,10005826664]⟩,⟨[fr32,fr1,fr2,fr4,fr14,fr6,fr7,fr40,fr88,fr85,fr86,fr89,fr90,fr91],[10,150436430,1544625604,1172591120,50029133320,142311090,14566660,242269053,616984684,280634195,484537606,14565915,227703138,546160041]⟩,⟨[fr32,fr1,fr13,fr2,fr4,fr14,fr6,fr7,fr35,fr40,fr85,fr86,fr87,fr92],[2,30087286,641862362,197180916,234518224,10005826664,28462218,2913332,427384170,220304558,56126839,440609016,220304558,406320234]⟩,⟨[fr32,fr1,fr28,fr13,fr4,fr6,fr7,fr83,fr40,fr85,fr86,fr79,fr106,fr12],[2,30087286,88783975,11318075,234518224,28462218,2913332,67720039,220304558,56126839,169728860,230203254,17144441,10005826664]⟩,⟨[fr32,fr1,fr55,fr107,fr4,fr14,fr6,fr7,fr83,fr40,fr85,fr86,fr79,fr91],[2,30087286,41952310,36125944,234518224,10005826664,28462218,2913332,85476834,220304558,56126839,98701680,188250944,106540770]⟩,⟨[fr32,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr40,fr85,fr86,fr79,fr106,fr92],[2,30087286,427384170,214478192,234518224,10005826664,28462218,2913332,220304558,56126839,440609016,230203254,220304558,406320234]⟩,⟨[fr32,fr1,fr13,fr4,fr14,fr6,fr7,fr83,fr40,fr85,fr86,fr79,fr106,fr108],[6,90261858,211522175,703554672,30017479992,85386654,8739996,203160117,660913674,168380517,509186580,779393737,51433323,88783975]⟩,⟨[fr32,fr1,fr13,fr4,fr14,fr6,fr8,fr40,fr85,fr86,fr79,fr74,fr90,fr89],[6,90261858,414682292,703554672,30017479992,85386654,8739996,254593440,168380517,509186580,576233620,160466790,114376142,291944092]⟩,⟨[fr32,fr1,fr13,fr4,fr14,fr6,fr8,fr40,fr85,fr86,fr79,fr74,fr90,fr108],[6,90261858,414682292,703554672,30017479992,85386654,8739996,254593440,168380517,509186580,576233620,160466790,406320234,291944092]⟩,⟨[fr32,fr1,fr28,fr4,fr14,fr6,fr8,fr35,fr40,fr85,fr86,fr79,fr90,fr117],[2,30087286,315775523,234518224,10005826664,28462218,2913332,2913034,111608945,56126839,223217790,118594607,108695613,80233395]⟩,⟨[fr32,fr1,fr28,fr4,fr14,fr6,fr8,fr35,fr40,fr85,fr86,fr79,fr90,fr119],[2,30087286,235542128,234518224,10005826664,28462218,2913332,56401964,84864480,56126839,169728860,38361212,135440078,53488930]⟩,⟨[fr32,fr1,fr13,fr4,fr14,fr6,fr8,fr40,fr85,fr86,fr79,fr74,fr89,fr90],[6,90261858,414682292,703554672,30017479992,85386654,8739996,254593440,168380517,509186580,576233620,160466790,291944092,114376142]⟩,⟨[fr32,fr1,fr4,fr14,fr6,fr8,fr83,fr40,fr84,fr85,fr86,fr79,fr128,fr132],[2,30087286,234518224,10005826664,28462218,2913332,33765814,107123808,22636150,56126839,169728860,230203254,2913034,100102050]⟩,⟨[fr32,fr1,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr108,fr140,fr117],[50,752182150,5862955600,248958997574,711555450,72833300,72833300,493621617,1403170975,4493488620,6384828788,629747438,593334513,375400680]⟩,⟨[fr32,fr1,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr108,fr117,fr140],[50,752182150,5862955600,248958997574,711555450,72833300,72833300,493621617,1403170975,4493488620,6384828788,629747438,375400680,593334513]⟩,⟨[fr32,fr1,fr13,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr108,fr144],[18,270785574,566846486,2110664016,90052439976,256159962,26219988,(-48860148),406320234,505141551,1527559740,2405901250,334071964,75080136]⟩,⟨[fr32,fr1,fr4,fr14,fr6,fr8,fr35,fr83,fr40,fr85,fr86,fr79,fr25,fr145],[4,60174572,469036448,20011653328,56924436,34288882,277670000,235542128,740915266,262406753,539661820,182736508,28462218,300306150]⟩,⟨[fr32,fr1,fr4,fr14,fr6,fr8,fr40,fr86,fr79,fr74,fr146,fr140,fr130,fr147],[28,421222004,3283255136,139223660528,398471052,40786648,(-376986585),961850966,3222845556,162690218,255083015,428956384,1571551492,549978119]⟩,⟨[fr32,fr1,fr4,fr14,fr6,fr26,fr35,fr40,fr84,fr85,fr86,fr79,fr27,fr147],[12,180523716,1407109344,60034959984,170773308,282828557,317786753,(-282828557),320931181,336761034,718067010,1063432771,300308549,450459225]⟩,⟨[fr32,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr40,fr85,fr86,fr79,fr140,fr160],[2,30087286,21063936,15242666,234518224,9948902228,28462218,2913332,2913332,18586771,119675436,230203254,28462218,75080136]⟩]
private theorem frk9:FQ.allOk 13 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr32,fr1,fr55,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr117,fr132],[10,150436430,14565170,1172591120,50029133320,142311090,14566660,14566660,217391226,280634195,898697724,1136451100,75080136,615182268]⟩,⟨[fr32,fr1,fr4,fr14,fr6,fr35,fr85,fr86,fr79,fr168,fr169,fr140,fr155],[10,150436430,1172591120,49588524204,142311090,469740946,280634195,881217732,681275324,14566660,48860148,220304558,364421266]⟩,⟨[fr32,fr1,fr55,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr169,fr132],[10,150436430,14565170,1172591120,50029133320,142311090,14566660,14566660,217391226,280634195,898697724,1136451100,75080136,540102132]⟩,⟨[fr32,fr1,fr28,fr13,fr4,fr14,fr6,fr40,fr85,fr86,fr79,fr168,fr169,fr170],[2,30087286,21063936,214478192,234518224,10005826664,28462218,220304558,56126839,440609016,230203254,2913332,406320234,220304558]⟩,⟨[fr32,fr1,fr4,fr14,fr6,fr35,fr40,fr84,fr85,fr86,fr79,fr173,fr174,fr175],[12,180523716,1407109344,60034959984,170773308,1068552128,(-132675482),471084256,787220259,1618985460,312667396,132675482,17479992,900918450]⟩,⟨[fr32,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr40,fr84,fr86,fr79,fr160,fr176],[9,135392787,276600590,510619669,1055332008,45026219988,128079981,31696765,31696765,90906439,427018836,1035914643,505141551,18586771]⟩,⟨[fr32,fr1,fr28,fr13,fr4,fr14,fr6,fr84,fr85,fr86,fr79,fr160,fr177],[2,30087286,89641700,43033782,234518224,10005826664,28462218,34288882,31696765,137155428,230203254,48860148,2913332]⟩,⟨[fr32,fr1,fr13,fr4,fr14,fr6,fr7,fr35,fr40,fr88,fr85,fr86,fr178,fr179],[2,30087286,100102050,234518224,10005826664,28462218,2913332,21063936,84864480,135440078,56126839,169728860,(-332620994),84864480]⟩,⟨[fr32,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr40,fr88,fr63,fr64],[6,93277892,244967790,150901419,686075574,168380517,60120346638,30017479992,8739996,30086084,90258252,65513871,(-30089990),(-90261858)]⟩,⟨[fr32,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr40,fr88,fr180,fr181],[6,93277892,244967790,150901419,686075574,168380517,60120346638,30017479992,8739996,30086084,90258252,65513871,(-2704),30087286]⟩,⟨[fr32,fr28,fr13,fr2,fr4,fr5,fr6,fr29,fr7,fr37,fr83,fr40,fr88,fr182],[6,93277892,150901419,244967790,535174155,168380517,60120346638,30017479992,8739996,60171868,30086084,90258252,65513871,30089990]⟩,⟨[fr184,fr1,fr33,fr3,fr4,fr5,fr6,fr29,fr185,fr7,fr34,fr35,fr36],[2,30087286,3405303,71364409,129089440,56126839,20058548200,10005826664,18432654,2913332,100,39496590,51924041]⟩,⟨[fr184,fr2,fr107,fr3,fr5,fr6,fr29,fr7,fr37,fr34,fr35,fr39,fr40,fr41],[2,222918654,41087892,2612796,116464666,20040115546,10005826664,2913332,30087286,112263170,21063936,88001548,(-41087892),60337827]⟩,⟨[fr184,fr13,fr4,fr5,fr6,fr29,fr42,fr7,fr37,fr34,fr35,fr40,fr43,fr44],[2,178617794,85389703,28462167,20427389572,10005826664,129091342,2913332,30087286,288270070,21063936,(-129091342),264009399,27664672]⟩,⟨[fr184,fr28,fr2,fr3,fr4,fr5,fr6,fr8,fr37,fr34,fr40,fr45,fr46,fr12],[2,21063936,113854070,25549184,44936550,94464504,28462218,2913332,30087286,24260722,2913332,38337665,66002286,10005826664]⟩,⟨[fr184,fr1,fr22,fr2,fr5,fr6,fr29,fr7,fr34,fr38,fr40,fr45,fr46,fr56],[2,30087286,7398580,164952438,100626322,20040115546,10005826664,2913332,13225648,6612774,(-6612774),51112257,94799956,35075290]⟩,⟨[fr184,fr2,fr107,fr3,fr5,fr6,fr29,fr7,fr35,fr39,fr40,fr45,fr63,fr64],[2,222918654,41087892,2612796,116464666,20040115546,10005826664,2913332,21063936,88001548,(-41087892),60337827,(-112263170),(-30087286)]⟩,⟨[fr184,fr2,fr3,fr5,fr14,fr6,fr37,fr34,fr35,fr40,fr45,fr74,fr75,fr76],[2,222918654,2612796,116464666,10005826664,28462218,30087286,112263170,21063936,(-41087892),16337053,41087892,2913332,88001548]⟩,⟨[fr184,fr22,fr13,fr4,fr14,fr6,fr37,fr34,fr45,fr75,fr77,fr78,fr79],[1,6612473,107239096,56925935,5002913332,14231109,15043643,15043693,27012720,1456666,17144441,110152279,132001973]⟩,⟨[fr184,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr37,fr40,fr45,fr81,fr25],[6,255848185,29031622,232912846,369207591,205260865,30017479992,85386654,45131079,90261858,45131079,36880348,192656377,36391083]⟩,⟨[fr184,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr26,fr37,fr34,fr40,fr45,fr27],[10,105319680,305261206,259750492,422689608,406320234,50029133320,142311090,117437912,150436430,385312754,(-117437912),125686039,132004572]⟩,⟨[fr184,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr37,fr34,fr40,fr45,fr82],[2,242945208,245858642,157553756,110938836,160466790,10005826664,28462218,2913332,30087286,288269866,(-129091240),104339951,132004572]⟩,⟨[fr184,fr1,fr28,fr4,fr6,fr8,fr35,fr83,fr40,fr84,fr85,fr86,fr79,fr12],[2,30087286,100102050,113851870,28462218,2913332,2913034,25026712,77993468,28462218,56126839,169728860,261090912,10005826664]⟩,⟨[fr184,fr1,fr28,fr13,fr4,fr6,fr7,fr83,fr40,fr85,fr86,fr79,fr87,fr12],[2,30087286,88783975,11318075,113851870,28462218,2913332,67720039,220304558,56126839,169728860,264003946,17144441,10005826664]⟩,⟨[fr184,fr1,fr2,fr4,fr14,fr6,fr7,fr40,fr88,fr85,fr86,fr89,fr90,fr91],[10,150436430,1375622144,569259350,50029133320,142311090,14566660,242269053,616984684,280634195,484537606,14565915,227703138,546160041]⟩,⟨[fr184,fr1,fr13,fr2,fr4,fr14,fr6,fr7,fr35,fr40,fr85,fr86,fr87,fr92],[2,30087286,641862362,163380224,113851870,10005826664,28462218,2913332,427384170,220304558,56126839,440609016,220304558,406320234]⟩,⟨[fr184,fr1,fr28,fr13,fr2,fr4,fr6,fr7,fr40,fr88,fr85,fr86,fr106,fr12],[2,30087286,21063936,79038114,277756366,113851870,28462218,2913332,84864480,135440078,56126839,169728860,84864480,10005826664]⟩,⟨[fr184,fr1,fr2,fr4,fr14,fr6,fr7,fr40,fr88,fr85,fr86,fr106,fr90,fr91],[10,150436430,1457191268,569259350,50029133320,142311090,14566660,245182236,640290148,280634195,490363972,29131830,216050406,537420492]⟩,⟨[fr184,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr40,fr85,fr86,fr79,fr106,fr92],[2,30087286,427384170,214478192,113851870,10005826664,28462218,2913332,220304558,56126839,440609016,264003946,220304558,406320234]⟩,⟨[fr184,fr1,fr13,fr4,fr14,fr6,fr7,fr83,fr40,fr85,fr86,fr79,fr106,fr108],[6,90261858,211522175,341555610,30017479992,85386654,8739996,203160117,660913674,168380517,509186580,880795813,51433323,88783975]⟩,⟨[fr184,fr1,fr13,fr4,fr14,fr6,fr8,fr40,fr85,fr86,fr79,fr74,fr90,fr89],[6,90261858,414682292,341555610,30017479992,85386654,8739996,254593440,168380517,509186580,677635696,160466790,114376142,291944092]⟩,⟨[fr184,fr1,fr13,fr4,fr14,fr6,fr8,fr40,fr85,fr86,fr79,fr74,fr90,fr108],[6,90261858,414682292,341555610,30017479992,85386654,8739996,254593440,168380517,509186580,677635696,160466790,406320234,291944092]⟩]
private theorem frk10:FQ.allOk 13 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr184,fr1,fr13,fr2,fr4,fr14,fr6,fr8,fr35,fr40,fr85,fr86,fr90,fr117],[2,30087286,315775523,163380224,113851870,10005826664,28462218,2913332,318688557,111608945,56126839,223217790,108695613,80233395]⟩,⟨[fr184,fr1,fr28,fr4,fr14,fr6,fr8,fr35,fr40,fr85,fr86,fr79,fr90,fr119],[2,30087286,235542128,113851870,10005826664,28462218,2913332,56401964,84864480,56126839,169728860,72161904,135440078,53488930]⟩,⟨[fr184,fr1,fr13,fr4,fr14,fr6,fr8,fr40,fr85,fr86,fr79,fr74,fr89,fr90],[6,90261858,414682292,341555610,30017479992,85386654,8739996,254593440,168380517,509186580,677635696,160466790,291944092,114376142]⟩,⟨[fr184,fr1,fr4,fr14,fr6,fr8,fr83,fr40,fr84,fr85,fr86,fr79,fr128,fr132],[2,30087286,113851870,10005826664,28462218,2913332,33765814,107123808,22636150,56126839,169728860,264003946,2913034,100102050]⟩,⟨[fr184,fr1,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr108,fr140,fr117],[50,752182150,2846296750,248958997574,711555450,72833300,72833300,493621617,1403170975,4493488620,7229846088,629747438,593334513,375400680]⟩,⟨[fr184,fr1,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr108,fr117,fr140],[50,752182150,2846296750,248958997574,711555450,72833300,72833300,493621617,1403170975,4493488620,7229846088,629747438,375400680,593334513]⟩,⟨[fr184,fr1,fr13,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr108,fr144],[18,270785574,566846486,1024666830,90052439976,256159962,26219988,(-48860148),406320234,505141551,1527559740,2710107478,334071964,75080136]⟩,⟨[fr184,fr1,fr4,fr14,fr6,fr8,fr35,fr83,fr40,fr85,fr86,fr79,fr25,fr145],[4,60174572,227703740,20011653328,56924436,34288882,277670000,235542128,740915266,262406753,539661820,250337892,28462218,300306150]⟩,⟨[fr184,fr1,fr4,fr14,fr6,fr8,fr40,fr86,fr79,fr74,fr146,fr140,fr130,fr147],[28,421222004,1593926180,139223660528,398471052,40786648,(-376986585),961850966,3696055244,162690218,255083015,428956384,1571551492,549978119]⟩,⟨[fr184,fr1,fr4,fr14,fr6,fr26,fr35,fr40,fr84,fr85,fr86,fr79,fr27,fr147],[12,180523716,683111220,60034959984,170773308,282828557,317786753,(-282828557),320931181,336761034,718067010,1266236923,300308549,450459225]⟩,⟨[fr184,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr40,fr85,fr86,fr79,fr140,fr160],[2,30087286,21063936,15242666,113851870,9948902228,28462218,2913332,2913332,18586771,119675436,264003946,28462218,75080136]⟩,⟨[fr184,fr1,fr55,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr117,fr132],[10,150436430,14565170,569259350,50029133320,142311090,14566660,14566660,217391226,280634195,898697724,1305454560,75080136,615182268]⟩,⟨[fr184,fr1,fr4,fr14,fr6,fr35,fr85,fr86,fr79,fr168,fr169,fr140,fr155],[10,150436430,569259350,49588524204,142311090,469740946,280634195,881217732,850278784,14566660,48860148,220304558,364421266]⟩,⟨[fr184,fr1,fr55,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr169,fr132],[10,150436430,14565170,569259350,50029133320,142311090,14566660,14566660,217391226,280634195,898697724,1305454560,75080136,540102132]⟩,⟨[fr184,fr1,fr28,fr13,fr4,fr14,fr6,fr40,fr85,fr86,fr79,fr168,fr169,fr170],[2,30087286,21063936,214478192,113851870,10005826664,28462218,220304558,56126839,440609016,264003946,2913332,406320234,220304558]⟩,⟨[fr184,fr1,fr4,fr14,fr6,fr35,fr40,fr84,fr85,fr86,fr79,fr173,fr174,fr175],[12,180523716,683111220,60034959984,170773308,1068552128,(-132675482),471084256,787220259,1618985460,515471548,132675482,17479992,900918450]⟩,⟨[fr184,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr40,fr84,fr86,fr79,fr160,fr176],[9,135392787,276600590,510619669,512333415,45026219988,128079981,31696765,31696765,90906439,427018836,1188017757,505141551,18586771]⟩,⟨[fr184,fr1,fr28,fr13,fr4,fr14,fr6,fr84,fr85,fr86,fr79,fr160,fr177],[2,30087286,89641700,43033782,113851870,10005826664,28462218,34288882,31696765,137155428,264003946,48860148,2913332]⟩,⟨[fr184,fr1,fr13,fr4,fr14,fr6,fr7,fr35,fr40,fr88,fr85,fr86,fr178,fr179],[2,30087286,100102050,113851870,10005826664,28462218,2913332,21063936,84864480,135440078,56126839,169728860,(-298820302),84864480]⟩,⟨[fr184,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr40,fr88,fr63,fr64],[6,93277892,143565714,150901419,324076512,168380517,60120346638,30017479992,8739996,30086084,90258252,65513871,(-30089990),(-90261858)]⟩,⟨[fr184,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr40,fr88,fr180,fr181],[6,93277892,143565714,150901419,324076512,168380517,60120346638,30017479992,8739996,30086084,90258252,65513871,(-2704),30087286]⟩,⟨[fr184,fr28,fr13,fr2,fr4,fr5,fr6,fr29,fr7,fr37,fr83,fr40,fr88,fr182],[6,93277892,150901419,143565714,173175093,168380517,60120346638,30017479992,8739996,60171868,30086084,90258252,65513871,30089990]⟩,⟨[fr188,fr1,fr13,fr33,fr4,fr5,fr6,fr29,fr185,fr7,fr34,fr35,fr36],[1,15412189,39749734,2312871,90766270,28409809,10029384860,5003287922,8835693,1643961,50,22809465,26560152]⟩,⟨[fr188,fr22,fr2,fr5,fr6,fr29,fr7,fr37,fr34,fr35,fr38,fr39,fr40,fr41],[3,39923460,796867119,153698569,30061647501,15009863766,4931883,46236567,250066385,183759610,101914834,329556638,(-101914834),170383976]⟩,⟨[fr188,fr13,fr4,fr5,fr6,fr29,fr42,fr7,fr37,fr34,fr35,fr40,fr43,fr44],[2,190365818,210405563,27946595,20440588768,10006575844,133163478,3287922,30824378,297151434,27947544,(-133163478),272902851,28873023]⟩,⟨[fr188,fr28,fr2,fr3,fr4,fr5,fr6,fr8,fr37,fr34,fr40,fr45,fr46,fr12],[2,27947544,111791778,25966874,168146737,96172295,27946646,3287922,30824378,24248634,3287922,39352677,68225649,10006575844]⟩,⟨[fr188,fr1,fr22,fr2,fr55,fr6,fr29,fr7,fr34,fr38,fr40,fr45,fr46,fr56],[2,30824378,21347946,223847608,20040694,20041098334,10006575844,3287922,238352258,119176079,(-119176079),62356461,14773000,168471569]⟩,⟨[fr188,fr22,fr2,fr5,fr6,fr29,fr7,fr35,fr38,fr39,fr40,fr45,fr63,fr64],[3,39923460,796867119,153698569,30061647501,15009863766,4931883,183759610,101914834,329556638,(-101914834),170383976,(-250066385),(-46236567)]⟩,⟨[fr188,fr2,fr4,fr5,fr14,fr6,fr37,fr34,fr35,fr40,fr45,fr74,fr75,fr76],[4,495136316,230445308,246259008,20013151688,55893292,61648756,238862984,55895088,(-88607014),31113925,88607014,6575844,203011694]⟩,⟨[fr188,fr22,fr13,fr4,fr14,fr6,fr37,fr34,fr45,fr75,fr77,fr78,fr79],[2,6574946,218311464,238352158,10006575844,27946646,30824378,30824478,54969961,3287922,34522490,223579158,272897402]⟩,⟨[fr188,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr37,fr40,fr45,fr81,fr25],[2,93638505,4658490,79533518,248496703,69388973,10006575844,27946646,15412239,30824378,15412239,12569355,65690961,12124317]⟩,⟨[fr188,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr37,fr34,fr45,fr81,fr27],[1,33975720,12604071,34629346,116542232,37263193,5003287922,13973323,15412189,15412239,8853384,20001948,1643961]⟩]
private theorem frk11:FQ.allOk 13 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr188,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr37,fr34,fr40,fr45,fr82],[1,122477526,124121538,81209086,118186193,82198972,5003287922,13973323,1643961,15412189,148575615,(-66581688),53789163,68225649]⟩,⟨[fr188,fr1,fr28,fr4,fr6,fr8,fr35,fr83,fr40,fr84,fr85,fr86,fr79,fr12],[3,46236567,163070599,357528237,41919969,4931883,2969658,40279003,125768892,41919969,85229427,258101498,406376445,15009863766]⟩,⟨[fr188,fr1,fr28,fr13,fr4,fr6,fr7,fr83,fr40,fr85,fr86,fr79,fr87,fr12],[6,92473134,290160545,35980653,715056474,83839938,9863766,206317913,670737474,170458854,516202996,818692206,51783735,30019727532]⟩,⟨[fr188,fr1,fr107,fr4,fr14,fr6,fr7,fr83,fr40,fr85,fr86,fr79,fr89,fr91],[4,61648756,66195542,476704316,20013151688,55893292,6575844,145540976,408792851,113639236,235421598,545794804,38365465,163070599]⟩,⟨[fr188,fr1,fr13,fr4,fr14,fr6,fr7,fr40,fr85,fr86,fr79,fr87,fr89,fr92],[4,61648756,436622928,476704316,20013151688,55893292,6575844,226866631,113639236,453733062,545794804,6574946,220291685,164396597]⟩,⟨[fr188,fr1,fr28,fr13,fr4,fr6,fr7,fr83,fr40,fr85,fr86,fr79,fr106,fr12],[6,92473134,290160545,35980653,715056474,83839938,9863766,206317913,670737474,170458854,516202996,818692206,51783735,30019727532]⟩,⟨[fr188,fr1,fr55,fr107,fr4,fr14,fr6,fr7,fr83,fr40,fr85,fr86,fr79,fr91],[1,15412189,23019279,20385432,119176079,5003287922,13973323,1643961,44058337,111789579,28409809,47345760,113429422,58032109]⟩,⟨[fr188,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr40,fr85,fr86,fr79,fr106,fr92],[1,15412189,220291685,109155732,119176079,5003287922,13973323,1643961,111789579,28409809,223579108,136448701,111789579,206317913]⟩,⟨[fr188,fr1,fr13,fr4,fr14,fr6,fr7,fr83,fr40,fr85,fr86,fr79,fr106,fr108],[18,277419402,688263049,2145169422,90059182596,251519814,29591298,618953739,2012212422,511376562,1548608988,2746237163,155351205,290160545]⟩,⟨[fr188,fr1,fr13,fr4,fr14,fr6,fr8,fr40,fr85,fr86,fr79,fr74,fr90,fr89],[9,138709701,653608394,1072584711,45029591298,125759907,14795649,387152472,255688281,774304494,1063641712,246596916,164396597,454557142]⟩,⟨[fr188,fr1,fr13,fr4,fr14,fr6,fr8,fr40,fr85,fr86,fr79,fr74,fr90,fr108],[9,138709701,653608394,1072584711,45029591298,125759907,14795649,387152472,255688281,774304494,1063641712,246596916,618953739,454557142]⟩,⟨[fr188,fr1,fr28,fr4,fr14,fr6,fr8,fr35,fr40,fr85,fr86,fr79,fr90,fr117],[1,15412189,164228990,119176079,5003287922,13973323,1643961,989886,56716770,28409809,113433490,80386006,55072809,41099486]⟩,⟨[fr188,fr1,fr28,fr4,fr14,fr6,fr8,fr35,fr40,fr85,fr86,fr79,fr90,fr119],[3,46236567,369388512,357528237,15009863766,41919969,4931883,85168630,129050824,85229427,258101498,117859560,206317913,82198972]⟩,⟨[fr188,fr1,fr13,fr4,fr14,fr6,fr8,fr40,fr85,fr86,fr79,fr74,fr89,fr90],[9,138709701,653608394,1072584711,45029591298,125759907,14795649,387152472,255688281,774304494,1063641712,246596916,454557142,164396597]⟩,⟨[fr188,fr1,fr4,fr14,fr6,fr8,fr83,fr40,fr84,fr85,fr86,fr79,fr128,fr132],[3,46236567,357528237,15009863766,41919969,4931883,49187977,155465472,35980653,85229427,258101498,409346103,2969658,163070599]⟩,⟨[fr188,fr1,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr108,fr140,fr117],[25,385304725,2979401975,124436168142,349333075,41099025,41099025,227713136,710245225,2285109160,3746606054,335388529,323014954,201395015]⟩,⟨[fr188,fr1,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr108,fr117,fr140],[25,385304725,2979401975,124436168142,349333075,41099025,41099025,227713136,710245225,2285109160,3746606054,335388529,201395015,323014954]⟩,⟨[fr188,fr1,fr13,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr108,fr144],[27,416129103,929235617,3217754133,135088773894,377279721,44386947,(-76450062),618953739,767064843,2322913482,4222514701,538399774,120837009]⟩,⟨[fr188,fr1,fr4,fr14,fr6,fr8,fr35,fr83,fr40,fr85,fr86,fr79,fr25,fr145],[4,61648756,476704316,20013151688,55893292,34522490,302154096,246259008,773299514,276709835,561562796,243640708,27946646,326141198]⟩,⟨[fr188,fr1,fr4,fr14,fr6,fr8,fr40,fr86,fr79,fr74,fr146,fr140,fr130,fr147],[4,61648756,476704316,19888402280,55893292,6575844,(-58303041),132892534,545794804,31188250,33690635,62374704,227278472,89585723]⟩,⟨[fr188,fr1,fr4,fr14,fr6,fr26,fr35,fr40,fr84,fr85,fr86,fr79,fr27,fr147],[12,184946268,1430112948,60039455064,167679876,305762137,337368301,(-305762137),329447417,340917708,706264794,1300016111,325489669,489211797]⟩,⟨[fr188,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr40,fr85,fr86,fr79,fr140,fr160],[2,30824378,27947544,22684942,238352158,9950682552,27946646,3287922,3287922,16540615,118362328,272897402,27946646,80558006]⟩,⟨[fr188,fr1,fr55,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr117,fr132],[5,77060945,4949430,595880395,25016439610,69866615,8219805,8219805,110145618,142049045,457021832,677294075,40279003,330439099]⟩,⟨[fr188,fr1,fr4,fr14,fr6,fr35,fr85,fr86,fr79,fr168,fr169,fr140,fr155],[5,77060945,595880395,24792860452,69866615,236748393,142049045,447158066,445495112,8219805,25483354,111789579,166879533]⟩,⟨[fr188,fr1,fr55,fr4,fr14,fr6,fr8,fr40,fr84,fr85,fr86,fr79,fr169,fr132],[5,77060945,4949430,595880395,25016439610,69866615,8219805,8219805,110145618,142049045,457021832,677294075,40279003,290160096]⟩,⟨[fr188,fr1,fr28,fr13,fr4,fr14,fr6,fr40,fr85,fr86,fr79,fr168,fr169,fr170],[1,15412189,13973772,109155732,119176079,5003287922,13973323,111789579,28409809,223579108,136448701,1643961,206317913,111789579]⟩,⟨[fr188,fr1,fr4,fr14,fr6,fr35,fr40,fr84,fr85,fr86,fr79,fr173,fr174,fr175],[4,61648756,476704316,20013151688,55893292,384240432,(-47563846),164172672,276709835,561562796,161554372,47563846,6575844,326141198]⟩,⟨[fr188,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr40,fr84,fr86,fr79,fr160,fr176],[9,138709701,311121302,519008203,1072584711,45029591298,125759907,31336264,31336264,92678677,433386786,1228038309,511376562,16540615]⟩,⟨[fr188,fr1,fr28,fr13,fr4,fr14,fr6,fr84,fr85,fr86,fr79,fr160,fr177],[1,15412189,48496262,22849507,119176079,5003287922,13973323,17261245,15668132,69044930,136448701,25483354,1643961]⟩,⟨[fr188,fr1,fr13,fr4,fr14,fr6,fr7,fr35,fr40,fr88,fr85,fr86,fr178,fr179],[3,46236567,163070599,357528237,15009863766,41919969,4931883,41921316,129050824,206317913,85229427,258101498,(-457846865),129050824]⟩,⟨[fr188,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr40,fr88,fr63,fr64],[1,19110968,21784791,25775962,116542232,28409809,10020549167,5003287922,1643961,5137196,15411588,11148564,(-5137847),(-15412189)]⟩,⟨[fr188,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr40,fr88,fr180,fr181],[3,57332904,65354373,77327886,349626696,85229427,30061647501,15009863766,4931883,15411588,46234764,33445692,(-1352),15412189]⟩]
private theorem frk12:FQ.allOk 13 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr188,fr28,fr13,fr2,fr4,fr5,fr6,fr29,fr7,fr37,fr83,fr40,fr88,fr182],[1,19110968,25775962,21784791,90766270,28409809,10020549167,5003287922,1643961,10274342,5137196,15411588,11148564,5137847]⟩]
private theorem frk13:FQ.allOk 13 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr32,fr1,fr22,fr4,fr14,fr6,fr8,fr83,fr40,fr86,fr79,fr127,fr128,fr129,fr130],[72,1083142296,11743713866,8442656064,360209759904,1024639848,104879952,2326594798,11304136860,13301890928,15701622324,370715259,7926625104,741430518,18869742768]⟩,⟨[fr184,fr1,fr22,fr4,fr14,fr6,fr8,fr83,fr40,fr86,fr79,fr127,fr128,fr129,fr130],[72,1083142296,11743713866,4098667320,360209759904,1024639848,104879952,2326594798,11304136860,13301890928,16918447236,370715259,7926625104,741430518,18869742768]⟩,⟨[fr188,fr1,fr22,fr4,fr14,fr6,fr8,fr83,fr40,fr86,fr79,fr127,fr128,fr129,fr130],[72,1109677608,11701350862,8580677688,360236730384,1006079256,118365192,2368471994,11495804412,13517717248,17362273692,376898361,8041006848,753796722,19166946936]⟩]
private theorem frk14:FQ.allOk 14 frc14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem peakE32gap0x66:EvenRules53 32 ⟨224498208,107239096,-115101627,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩:=by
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 6 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so un ut yn hg ie hw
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 2 ζ h.q.hi h.bi h.so un ut av yn cm hg ie high.eq d1x0 d2x0
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 3 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ay cm hg high.eq d0x0 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 h.b0 h.so ie high.eq d0x0 d1x0 d2x0 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 un ut yn hg la high.eq d0x0 d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 high.eq d1x0 d2x0 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 5 ζ h.q.he.2 h.q.hv.1 h.so un ut yn ie la hw high.eq d0x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d2x1 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 6 ζ h.q.hv.1 h.bi h.so h.pay.pole.1 un cm hg ie high.eq d0x0 d2x1 d3x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 7 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 un cm hg d0x0 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x1 d6x1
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
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 13 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un yn high.eq high.w2 d0x0 d1x0 d5x1 d5x2 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 14 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ie high.eq d0x0 d1x0 d3x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.he.2 h.q.ha hg lm d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.hi high.eq d1x0 d2x0 d3x0 d5x1 d5x2 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 16 ζ h.q.hc h.q.hv.2 h.q.ha h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 19 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 20 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 21 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 21 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 22 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d4x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x0 d4x0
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
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d3x1 d5x0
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
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d3x1 d6x0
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
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d3x1 d6x0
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
theorem peakE32gap1x66:EvenRules53 32 ⟨164165031,107239096,-132001973,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩:=by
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 14 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 11 ζ h.q.hc h.q.hr h.b0 h.bi h.so un ut ue yn hg ie hw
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
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so un ut yn hg la high.eq d0x0 d1x0 d5x0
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
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x1 d6x1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 19 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm high.eq d0x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 20 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya cm hg high.eq d0x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 21 ζ h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm hg high.eq d0x0 d2x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 22 ζ h.q.hc h.q.he.1 h.bi un ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 23 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d0x0 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 24 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un yn high.eq high.w2 d0x0 d1x0 d5x1 d5x2 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 25 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ie high.eq d0x0 d1x0 d3x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.he.2 h.q.ha hg lm d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.hi high.eq d1x0 d2x0 d3x0 d5x1 d5x2 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 26 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi un yn high.eq high.w2 d0x0 d1x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 27 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un yn high.eq high.w2 d0x0 d1x0 d4x0 d5x2 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 29 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 30 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 31 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d3x2 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d3x2 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 1 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d4x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x0 d4x0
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
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d3x1 d5x0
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
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d3x1 d6x0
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
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d3x1 d6x0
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
theorem peakE32gap2x66:EvenRules53 32 ⟨228331811,109155732,-136448701,56819618,37708716,-66580389,-54969961,1643961,15412189,80554161,0,5000000000,50,0,0,0,0⟩:=by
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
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
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 26 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 un ut yn hg la high.eq d0x0 d1x0 d5x0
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
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x1 d6x1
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
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 6 ζ h.q.hc h.q.hv.2 h.q.ha h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 8 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 9 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 10 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 11 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 11 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 12 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d4x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x0 d4x0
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
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d3x1 d5x0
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
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d3x1 d6x0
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
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d3x1 d6x0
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
