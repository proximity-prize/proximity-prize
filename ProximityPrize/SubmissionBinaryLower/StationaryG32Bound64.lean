import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35266273 (.sub (.v 0) (.v 1))) (.mul 2633261 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 7130991 (.v 3))) (.mul 8186014 (.sub (.v 4) (.v 5)))) (.mul (-15316406) (.v 6))) (.mul (-4349901) (.sub (.v 7) (.v 5)))) (.mul 216028 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 478639 (.v 11))) (.mul 256891 (.v 12))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr5:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr11:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr13:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr18:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr19:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr21:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr22:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr23:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 14)))
private noncomputable def fr24:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul 2 (.v 7)))
private noncomputable def fr25:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr26:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr27:FQ.R:=.le (.sub (.v 13) (.v 14)) (.mul 2 (.k 0))
private noncomputable def fr28:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr29:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr30:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr31:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr32:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fr33:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr34:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr35:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr36:FQ.R:=.le (.add (.sub (.v 13) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr37:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 13))
private noncomputable def fr38:FQ.R:=.le (.neg (.k 32)) (.v 11)
private noncomputable def fr39:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fr40:FQ.R:=.le (.mul (-4) (.k 32)) (.v 12)
private noncomputable def fr41:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def fr42:FQ.R:=.le (.mul (-8) (.k 32)) (.v 12)
private noncomputable def fr43:FQ.R:=.le (.mul 3 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr44:FQ.R:=.le (.mul (-12) (.k 32)) (.v 12)
private noncomputable def fr45:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr47:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fr48:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr49:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35266273 (.sub (.v 0) (.v 1))) (.mul 2633261 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 7130991 (.v 3))) (.mul 8186014 (.sub (.v 4) (.v 5)))) (.mul (-15316406) (.v 6))) (.mul (-4349901) (.sub (.v 7) (.v 5)))) (.mul 216028 (.v 8))) (.mul 10562446 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-4226529) (.v 13))) (.mul 20 (.v 10))) (.mul 478639 (.v 11))) (.mul 256891 (.v 12))) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr51:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr52:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr53:FQ.R:=.le (.sub (.v 13) (.k 32)) (.v 8)
private noncomputable def fr54:FQ.R:=.le (.k 32) (.v 13)
private noncomputable def fr55:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fr56:FQ.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def fr57:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35266273 (.sub (.v 0) (.v 1))) (.mul 2633261 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 7130991 (.v 3))) (.mul 8186014 (.sub (.v 4) (.v 5)))) (.mul (-15316406) (.v 6))) (.mul (-4349901) (.sub (.v 7) (.v 5)))) (.mul 216028 (.v 8))) (.mul 10562446 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-4226529) (.v 14))) (.mul 20 (.v 10))) (.mul 478639 (.v 11))) (.mul 256891 (.v 12))) (.k 0)
private noncomputable def fr58:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr59:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 13)
private noncomputable def fr60:FQ.R:=.le (.sub (.v 14) (.k 32)) (.v 8)
private noncomputable def fr61:FQ.R:=.le (.k 32) (.v 14)
private noncomputable def fr62:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr63:FQ.R:=.le (.add (.mul 2 (.v 14)) (.v 13)) (.add (.v 7) (.v 4))
private noncomputable def fr64:FQ.R:=.le (.v 13) (.v 4)
private noncomputable def fr65:FQ.R:=.le (.mul 2 (.k 32)) (.v 13)
private noncomputable def fr66:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr67:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 32)
private noncomputable def fr68:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def fr69:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr70:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 12)
private noncomputable def fr71:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr72:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr73:FQ.R:=.le (.mul 5 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr74:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr75:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr76:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def fr77:FQ.R:=.le (.mul (-5) (.k 32)) (.v 12)
private noncomputable def fr78:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 13) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fr79:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr80:FQ.R:=.le (.v 14) (.k 32)
private noncomputable def fr81:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fr82:FQ.R:=.le (.v 15) (.mul 2 (.k 32))
private noncomputable def fr83:FQ.R:=.le (.mul 2 (.k 32)) (.v 11)
private noncomputable def fr84:FQ.R:=.le (.mul 2 (.k 32)) (.v 12)
private noncomputable def fr85:FQ.R:=.le (.v 14) (.mul 2 (.k 32))
private noncomputable def fr86:FQ.R:=.le (.v 15) (.mul 3 (.k 32))
private noncomputable def fr87:FQ.R:=.le (.mul 9 (.k 32)) (.v 12)
private noncomputable def fr88:FQ.R:=.le (.v 14) (.mul 3 (.k 32))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr90:FQ.R:=.le (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.mul 6 (.v 0))) (.mul 4 (.v 2))
private noncomputable def fr91:FQ.R:=.le (.v 4) (.v 3)
private noncomputable def fr92:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr93:FQ.R:=.eq (.v 2) (.sub (.v 3) (.v 5))
private noncomputable def fr94:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr95:FQ.R:=.le (.v 2) (.neg (.k 1))
private noncomputable def fr96:FQ.R:=.eq (.v 13) (.k 32)
private noncomputable def fr97:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def fr98:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fr99:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr100:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr101:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr102:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr103:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr104:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 11)
private noncomputable def fr105:FQ.R:=.le (.mul 2 (.k 32)) (.v 14)
private noncomputable def fr106:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 15))) (.v 12)
private noncomputable def fr107:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr108:FQ.R:=.le (.sub (.v 14) (.k 32)) (.v 11)
private noncomputable def fr109:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 14))) (.v 12)
private noncomputable def fr110:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr111:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def fr112:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr113:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr114:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 32))
private noncomputable def fr115:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 32))
private noncomputable def fr116:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 13)) (.v 0))
private noncomputable def fr117:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr118:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 13)) (.v 4))
private noncomputable def fr119:FQ.R:=.le (.mul (-9) (.k 32)) (.v 12)
private noncomputable def fr120:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def fr121:FQ.R:=.le (.mul (-6) (.k 32)) (.v 12)
private noncomputable def fr122:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 14))
private noncomputable def fr123:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr124:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def fr125:FQ.R:=.le (.mul (-3) (.k 32)) (.v 12)
private noncomputable def fr126:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def fr127:FQ.R:=.le (.mul 0 (.k 32)) (.v 12)
private noncomputable def fr128:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def fr129:FQ.R:=.eq (.v 14) (.k 32)
private noncomputable def fr130:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fr131:FQ.R:=.le (.v 13) (.k 1)
private noncomputable def fr132:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr133:FQ.R:=.le (.k 2) (.v 13)
private noncomputable def fr134:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr135:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def fr136:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr137:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 32))
private noncomputable def fr138:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 11))
private noncomputable def fr139:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr140:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr141:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def fr142:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def fr143:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 32))
private noncomputable def fr144:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 11))
private noncomputable def fr145:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr146:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr147:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr148:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def fr149:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr150:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def fr151:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr152:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr153:FQ.R:=.eq (.v 14) (.mul 2 (.k 32))
private noncomputable def fr154:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr155:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 32))
private noncomputable def fr156:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 32))
private noncomputable def fr157:FQ.R:=.le (.mul 11 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr158:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr159:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr160:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr161:FQ.R:=.eq (.v 5) (.mul 2 (.k 32))
private noncomputable def fr162:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr163:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr164:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr165:FQ.R:=.eq (.v 4) (.mul 2 (.k 32))
private noncomputable def fr166:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr167:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr168:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def fr169:FQ.R:=.le (.v 13) (.k 0)
private noncomputable def fr170:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr171:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 13))
private noncomputable def fr172:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13))
private noncomputable def fr173:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 13)
private noncomputable def fr174:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr175:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr176:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr177:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def fr178:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr179:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr180:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr181:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr182:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr183:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr184:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr185:FQ.R:=.eq (.v 7) (.mul 2 (.k 32))
private noncomputable def fr186:FQ.R:=.le (.mul 11 (.k 32)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr187:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def fr188:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 15)
private noncomputable def fr189:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def fr190:FQ.R:=.le (.v 15) (.k 70)
private noncomputable def fr191:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def fr192:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr193:FQ.R:=.eq (.v 6) (.mul 2 (.k 32))
private noncomputable def fr194:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr195:FQ.R:=.le (.v 2) (.k 43)
private noncomputable def fr196:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 4)
private noncomputable def fr197:FQ.R:=.eq (.v 14) (.mul 3 (.k 32))
private noncomputable def fr198:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr199:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 32))
private noncomputable def fr200:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 32))
private noncomputable def fr201:FQ.R:=.eq (.v 5) (.mul 3 (.k 32))
private noncomputable def fr202:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 31))
private noncomputable def fr203:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr204:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr205:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.k 0)
private noncomputable def fr206:FQ.R:=.eq (.v 13) (.mul 3 (.k 32))
private noncomputable def fr207:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 8))
private noncomputable def fr208:FQ.R:=.le (.mul 17 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr209:FQ.R:=.le (.mul 4 (.k 32)) (.v 14)
private noncomputable def fr210:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def fr211:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5465953 (.v 3))) (.mul 6819610 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3221285) (.sub (.v 7) (.v 5)))) (.mul 138180 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 383907 (.v 11))) (.mul 2944 (.v 13))) (.mul 244161 (.v 12))) (.k 0)
private noncomputable def fr212:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def fr213:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr214:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5465953 (.v 3))) (.mul 6819610 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3221285) (.sub (.v 7) (.v 5)))) (.mul 138180 (.v 8))) (.mul 7981269 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3741856) (.v 13))) (.mul 20 (.v 10))) (.mul 383907 (.v 11))) (.mul 2944 (.v 14))) (.mul 244161 (.v 12))) (.k 0)
private noncomputable def fr215:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def fr216:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 31))
private noncomputable def fr217:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.neg (.k 9)))
private noncomputable def fr218:FQ.R:=.le (.mul 32 (.add (.neg (.k 9)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr219:FQ.R:=.eq (.v 13) (.mul 2 (.k 32))
private noncomputable def fr220:FQ.R:=.eq (.v 8) (.v 13)
private noncomputable def fr221:FQ.R:=.le (.mul 4 (.k 32)) (.v 13)
private noncomputable def fr222:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5465953 (.v 3))) (.mul 6819610 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3221285) (.sub (.v 7) (.v 5)))) (.mul 138180 (.v 8))) (.mul 7981269 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3741856) (.v 14))) (.mul 20 (.v 10))) (.mul 383907 (.v 11))) (.mul 2944 (.v 15))) (.mul 244161 (.v 12))) (.k 0)
private noncomputable def fr223:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def fr224:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr225:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr226:FQ.R:=.le (.v 3) (.k 14)
private noncomputable def fr227:FQ.R:=.le (.v 4) (.k 36)
private noncomputable def fr228:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 3)
private noncomputable def fr229:FQ.R:=.le (.k 32) (.v 4)
private noncomputable def fr230:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 32)
private noncomputable def fr231:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 3)) (.add (.v 2) (.v 1))
private noncomputable def fr232:FQ.R:=.le (.v 1) (.k 36)
private noncomputable def fr233:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fr234:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr235:FQ.R:=.le (.add (.k 36) (.k 1)) (.v 4)
private noncomputable def fr236:FQ.R:=.le (.v 7) (.k 28)
private noncomputable def fr237:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 1)
private noncomputable def fr238:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 1))
private noncomputable def fr239:FQ.R:=.le (.v 0) (.k 16)
private noncomputable def fr240:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 7)
private noncomputable def fr241:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 3)
private noncomputable def fr242:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5465953 (.v 3))) (.mul 6819610 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3221285) (.sub (.v 7) (.v 5)))) (.mul 138180 (.v 8))) (.mul 7981269 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3741856) (.v 14))) (.mul 20 (.v 10))) (.mul 383907 (.v 11))) (.mul 2944 (.v 16))) (.mul 244161 (.v 12))) (.k 0)
private noncomputable def fr243:FQ.R:=.le (.neg (.k 32)) (.v 16)
private noncomputable def fr244:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5465953 (.v 3))) (.mul 6819610 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3221285) (.sub (.v 7) (.v 5)))) (.mul 138180 (.v 8))) (.mul 7981269 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3741856) (.v 13))) (.mul 20 (.v 10))) (.mul 383907 (.v 11))) (.mul 2944 (.v 15))) (.mul 244161 (.v 12))) (.k 0)
private noncomputable def fr245:FQ.R:=.le (.neg (.k 32)) (.v 15)
private noncomputable def fr246:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr247:FQ.R:=.le (.k 32) (.v 16)
private noncomputable def fr248:FQ.R:=.le (.k 32) (.v 15)
private noncomputable def fr249:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr250:FQ.R:=.le (.mul 3 (.k 32)) (.v 14)
private noncomputable def fr251:FQ.R:=.le (.sub (.v 14) (.mul 2 (.k 32))) (.v 15)
private noncomputable def fr252:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5465953 (.v 3))) (.mul 6819610 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3221285) (.sub (.v 7) (.v 5)))) (.mul 138180 (.v 8))) (.mul 7981269 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3741856) (.v 15))) (.mul 20 (.v 10))) (.mul 383907 (.v 11))) (.mul 2944 (.v 16))) (.mul 244161 (.v 12))) (.k 0)
private noncomputable def fr253:FQ.R:=.le (.mul (-2) (.k 32)) (.v 16)
private noncomputable def fr254:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 14))
private noncomputable def fr255:FQ.R:=.le (.sub (.v 13) (.v 14)) (.v 13)
private noncomputable def fr256:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 13)) (.v 4))
private noncomputable def fr257:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def fr258:FQ.R:=.eq (.v 15) (.k 32)
private noncomputable def fr259:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr260:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr261:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr262:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr263:FQ.R:=.le (.v 3) (.k 45)
private noncomputable def fr264:FQ.R:=.eq (.v 15) (.mul 2 (.k 32))
private noncomputable def fr265:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr266:FQ.R:=.le (.add (.k 45) (.k 1)) (.v 3)
private noncomputable def fr267:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr268:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr269:FQ.R:=.le (.v 2) (.k 45)
private noncomputable def fr270:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 6)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr271:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr272:FQ.R:=.le (.add (.k 45) (.k 1)) (.v 2)
private noncomputable def fr273:FQ.R:=.le (.v 8) (.k 32)
private noncomputable def fr274:FQ.R:=.le (.v 5) (.k 85)
private noncomputable def fr275:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def fr276:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr277:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr278:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def fr279:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr280:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr281:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr282:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr283:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr284:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr285:FQ.R:=.eq (.v 6) (.mul 3 (.k 32))
private noncomputable def fr286:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 32))
private noncomputable def fr287:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr288:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 21))
private noncomputable def fr289:FQ.R:=.le (.mul 32 (.add (.k 21) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr290:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 44))
private noncomputable def fr291:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr292:FQ.R:=.le (.v 7) (.k 176)
private noncomputable def fr293:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 22))
private noncomputable def fr294:FQ.R:=.le (.add (.k 176) (.k 1)) (.v 7)
private noncomputable def fr295:FQ.R:=.le (.mul 32 (.add (.k 22) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr296:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 46))
private noncomputable def fr297:FQ.R:=.le (.mul 2 (.add (.k 46) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr298:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 23))
private noncomputable def fr299:FQ.R:=.le (.mul 32 (.add (.k 23) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr300:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 48))
private noncomputable def fr301:FQ.R:=.le (.mul 2 (.add (.k 48) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr302:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 24))
private noncomputable def fr303:FQ.R:=.le (.mul 32 (.add (.k 24) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr304:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 50))
private noncomputable def fr305:FQ.R:=.le (.mul 2 (.add (.k 50) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr306:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 25))
private noncomputable def fr307:FQ.R:=.le (.mul 32 (.add (.k 25) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr308:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 52))
private noncomputable def fr309:FQ.R:=.le (.mul 2 (.add (.k 52) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr310:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 26))
private noncomputable def fr311:FQ.R:=.le (.mul 32 (.add (.k 26) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr279,fr100],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr99,fr100,fr101],[1,1,1]⟩,⟨[fr237,fr238,fr239],[1,1,2]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr66,fr67],[1,1]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr158,fr2,fr26,fr175,fr176],[3,2,1,1,2]⟩]
private theorem frk3:FQ.allOk 4 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr163,fr164,fr165,fr166,fr167,fr168],[2,(-1),(-2),1,1,4]⟩,⟨[fr229,fr230,fr231,fr232,fr233,fr234],[12,1,6,10,(-6),2]⟩]
private theorem frk4:FQ.allOk 5 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr89,fr90,fr91,fr92,fr93,fr94,fr95],[6,1,6,6,(-7),5,11]⟩,⟨[fr140,fr141,fr142,fr143,fr144,fr145,fr146],[10,12,(-6),1,10,(-6),2]⟩,⟨[fr158,fr89,fr159,fr16,fr160,fr161,fr162],[5,3,3,3,1,(-4),6]⟩,⟨[fr158,fr89,fr159,fr16,fr160,fr201,fr202],[5,3,3,3,1,(-4),6]⟩,⟨[fr158,fr20,fr276,fr280,fr281,fr284],[2,1,1,(-3),1,1]⟩,⟨[fr178,fr276,fr280,fr281,fr181],[1,1,(-5),1,1]⟩]
private theorem frk5:FQ.allOk 6 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr89,fr159,fr191,fr178,fr192,fr193,fr194,fr195],[3,2,3,1,1,(-4),3,6]⟩,⟨[fr89,fr159,fr6,fr259,fr260,fr193,fr261,fr262],[3,3,5,1,(-1),(-6),1,9]⟩,⟨[fr158,fr6,fr259,fr260,fr276,fr193,fr277,fr262],[29,24,7,(-3),3,(-34),12,51]⟩,⟨[fr158,fr159,fr260,fr276,fr193,fr280,fr281,fr282],[3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[fr158,fr159,fr260,fr276,fr285,fr280,fr281,fr286],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem frk6:FQ.allOk 7 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr15,fr28,fr14,fr89,fr110,fr111,fr112,fr113,fr114],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr15,fr28,fr14,fr89,fr110,fr111,fr112,fr113,fr115],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr89,fr177,fr178,fr179,fr180,fr181,fr182],[3,1,3,1,2,2,1]⟩,⟨[fr89,fr159,fr92,fr183,fr184,fr185,fr186,fr187],[12,8,4,4,12,8,3,12]⟩,⟨[fr267,fr183,fr184,fr185,fr186,fr174,fr268,fr269],[14,4,12,8,3,6,6,12]⟩]
private theorem frk7:FQ.allOk 8 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr94,fr15,fr89,fr134,fr135,fr136,fr137,fr138,fr139],[7,5,2,2,6,(-3),1,1,3]⟩,⟨[fr267,fr184,fr185,fr186,fr174,fr270,fr271,fr272,fr273,fr274],[168,(-44),(-88),9,84,4,4,124,8,164]⟩]
private theorem frk8:FQ.allOk 9 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[1,216028,29683602,2949410,20,2949710,3835513,5898221,3835813,2632662,(-1232171),478639,256891,5000000000]⟩,⟨[fr0,fr1,fr14,fr15,fr16,fr3,fr4,fr17,fr18,fr7,fr10,fr11,fr12,fr19],[2,432056,94632714,325064000,72938250,65266024,40,9996163887,3836113,125265526,(-56566222),957278,513782,172836288]⟩,⟨[fr0,fr1,fr20,fr2,fr4,fr17,fr5,fr6,fr8,fr10,fr11,fr12,fr21,fr22],[2,432056,5266522,65266024,40,10000000000,1,53593396,30632811,8699802,957278,513782,22960586,22961784]⟩,⟨[fr0,fr1,fr28,fr2,fr3,fr4,fr17,fr18,fr10,fr11,fr12,fr25,fr26,fr29],[2,432056,10041334,57612096,7653928,40,9996163887,3836113,1045874,957278,513782,15326154,20608576,30632812]⟩,⟨[fr0,fr1,fr15,fr2,fr4,fr17,fr18,fr7,fr9,fr10,fr11,fr12,fr25,fr30],[2,432056,2353208,65266024,40,9996163887,3836113,17695262,22961784,(-14261982),957278,513782,7672226,10024234]⟩,⟨[fr0,fr1,fr38,fr15,fr28,fr16,fr2,fr4,fr5,fr6,fr18,fr9,fr39,fr40],[4,864112,1914556,4706416,35390524,2396,130532048,80,15342056,39984655548,20000000000,45923568,(-7130991),1027564]⟩,⟨[fr0,fr1,fr38,fr15,fr28,fr16,fr2,fr4,fr5,fr6,fr18,fr9,fr41,fr42],[4,864112,1914556,4706416,35390524,2396,130532048,80,15342056,39984655548,20000000000,45923568,(-7130991),1027564]⟩,⟨[fr0,fr1,fr38,fr15,fr28,fr16,fr2,fr4,fr5,fr6,fr18,fr9,fr43,fr44],[4,864112,1914556,4706416,35390524,2396,130532048,80,15342056,39984655548,20000000000,45923568,7130991,1027564]⟩,⟨[fr0,fr1,fr38,fr20,fr2,fr3,fr4,fr6,fr18,fr7,fr45,fr46,fr47,fr48],[2,432056,957278,5265324,57620645,7645379,40,19992327774,10000000000,30632812,25647,15317605,2551661,513782]⟩]
private theorem frk9:FQ.allOk 13 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr20,fr2,fr4,fr17,fr10,fr11,fr12,fr24,fr31,fr32,fr33,fr34,fr35],[1,216028,2633261,32633012,20,5000000000,(-18611883),478639,256891,11480892,30632811,11480892,3836113,15316406,26797897]⟩,⟨[fr0,fr1,fr28,fr2,fr3,fr4,fr17,fr18,fr7,fr9,fr10,fr11,fr12,fr36,fr37],[6,1296168,20659870,193444864,2353208,120,29988491661,11508339,30072708,61825728,12660242,2871834,1541346,50739772,25369886]⟩,⟨[fr49,fr38,fr50,fr28,fr51,fr2,fr3,fr4,fr6,fr18,fr52,fr53,fr54,fr55,fr56],[1,478639,4753960,12683744,7679265,31365803,1267209,20,10009044118,5000000000,12880231,216028,6196143,256891,5103322]⟩,⟨[fr49,fr38,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr53,fr54,fr39,fr44,fr56],[4,1914556,19015840,50734976,115224192,15307856,80,39995220392,20000000000,10564844,864112,45262612,522937,1027564,30652308]⟩,⟨[fr49,fr38,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr53,fr64,fr39,fr44,fr65],[4,1914556,19015840,20082668,115224192,15307856,80,40025872700,20000000000,41217152,864112,30652308,522937,1027564,14610304]⟩,⟨[fr49,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr53,fr64,fr68,fr69,fr70,fr11],[4,4405536,20082668,115224192,15307856,80,40025872700,20000000000,41217152,864112,16042004,14610304,2559755,1027564,1914556]⟩,⟨[fr49,fr38,fr50,fr20,fr2,fr4,fr6,fr18,fr52,fr53,fr71,fr64,fr72,fr70,fr43],[4,1914556,18318288,8440388,129834496,80,40104396584,20000000000,119741036,864112,697552,16042004,43133360,1027564,9864907]⟩,⟨[fr49,fr38,fr50,fr20,fr2,fr4,fr6,fr18,fr52,fr53,fr71,fr64,fr72,fr73,fr40],[4,1914556,18318288,8440388,129834496,80,40104396584,20000000000,119741036,864112,697552,16042004,43133360,6782215,1027564]⟩,⟨[fr49,fr38,fr50,fr20,fr2,fr4,fr6,fr18,fr52,fr53,fr71,fr64,fr72,fr74,fr44],[4,1914556,18318288,8440388,129834496,80,40104396584,20000000000,119741036,864112,697552,16042004,43133360,6782215,1027564]⟩,⟨[fr49,fr1,fr2,fr3,fr4,fr5,fr6,fr18,fr75,fr79,fr96,fr97,fr87,fr26,fr22],[1,216028,32512732,120280,20,4753960,9996163887,5000000000,1836920,797567,4226529,478639,256891,26961423,8727351]⟩,⟨[fr49,fr1,fr50,fr15,fr28,fr2,fr3,fr4,fr6,fr18,fr75,fr96,fr97,fr87,fr98],[2,432056,9507920,25369886,25367488,49949019,15317005,40,19992327774,10000000000,16372028,8453058,957278,513782,22989231]⟩,⟨[fr49,fr1,fr28,fr2,fr3,fr4,fr17,fr102,fr75,fr96,fr97,fr87,fr31,fr33,fr103],[1,216028,2111550,28806048,3826964,20,5000000000,2909117,522937,4226529,478639,256891,10304288,3836113,7663077]⟩,⟨[fr49,fr1,fr38,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr102,fr96,fr120,fr121,fr123],[4,864112,1914556,8446200,115224192,15307856,80,40025872700,20000000000,41217152,11636468,16906116,522937,1027564,30652308]⟩,⟨[fr49,fr1,fr38,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr102,fr96,fr126,fr127,fr147],[4,864112,1914556,8446200,115224192,15307856,80,40025872700,20000000000,41217152,11636468,16906116,522937,1027564,30652308]⟩,⟨[fr49,fr1,fr38,fr50,fr28,fr2,fr4,fr6,fr18,fr52,fr149,fr151,fr96,fr74,fr42],[12,2592336,5743668,26468404,106171572,391596144,240,119970097148,60000000000,16130504,61322914,15289558,111876580,21392973,3082692]⟩,⟨[fr49,fr1,fr38,fr50,fr28,fr2,fr4,fr6,fr18,fr52,fr149,fr151,fr96,fr44,fr152],[12,2592336,5743668,26468404,106171572,391596144,240,119970097148,60000000000,16130504,61322914,15289558,111876580,3082692,21392973]⟩,⟨[fr49,fr38,fr50,fr28,fr2,fr4,fr6,fr18,fr52,fr149,fr151,fr206,fr207,fr125,fr208],[12,5743668,26468404,106171572,391596144,240,119970097148,60000000000,16130504,61322914,15289558,110148356,864112,3082692,21392973]⟩,⟨[fr211,fr1,fr20,fr15,fr2,fr4,fr6,fr18,fr8,fr9,fr45,fr10,fr11,fr58,fr12],[1,138180,6988788,1201,15675775,20,10003598325,5000000000,3598325,8686637,601,(-5465352),383907,2944,244161]⟩,⟨[fr211,fr1,fr38,fr212,fr14,fr20,fr2,fr4,fr6,fr18,fr213,fr8,fr9,fr39,fr40],[4,552720,1535628,11776,2404,27952750,62703100,80,40014390898,20000000000,2402,14390898,34748952,(-5465953),976644]⟩,⟨[fr211,fr1,fr38,fr212,fr14,fr20,fr2,fr4,fr6,fr18,fr213,fr8,fr9,fr41,fr42],[4,552720,1535628,11776,2404,27952750,62703100,80,40014390898,20000000000,2402,14390898,34748952,(-5465953),976644]⟩,⟨[fr211,fr1,fr38,fr212,fr14,fr20,fr15,fr2,fr4,fr6,fr18,fr8,fr9,fr43,fr44],[4,552720,1535628,11776,2404,27955152,4804,62703100,80,40014393300,20000000000,14393300,34748952,5465953,976644]⟩,⟨[fr211,fr1,fr38,fr212,fr50,fr20,fr2,fr4,fr6,fr18,fr7,fr45,fr46,fr47,fr48],[2,276360,767814,5888,10179026,21171824,31351550,40,19992803350,10000000000,14390898,17374476,7196650,1944839,488322]⟩]
private theorem frk10:FQ.allOk 14 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr0,fr1,fr2,fr4,fr17,fr18,fr23,fr7,fr9,fr10,fr11,fr12,fr24,fr25,fr26,fr27],[2,432056,65266024,40,9996163887,3836113,5012117,12683145,17949667,(-19274099),957278,513782,5012117,17696460,12683143,5012117]⟩,⟨[fr57,fr38,fr50,fr28,fr58,fr2,fr3,fr4,fr6,fr18,fr59,fr60,fr61,fr62,fr55,fr63],[20,9572780,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,4320560,103703828,2527379,5137820,91956924]⟩,⟨[fr57,fr38,fr50,fr28,fr58,fr2,fr3,fr4,fr6,fr18,fr59,fr60,fr61,fr39,fr44,fr63],[20,9572780,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,4320560,103703828,17940839,5137820,91956924]⟩,⟨[fr49,fr1,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr54,fr79,fr11,fr80,fr77,fr81],[2,432056,9507920,25890425,58135033,7130991,40,19997087259,10000000000,4759485,22199250,522937,957278,7663077,513782,7663077]⟩,⟨[fr49,fr1,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr54,fr79,fr85,fr83,fr84,fr81],[2,432056,9507920,25890425,58135033,7130991,40,19997087259,10000000000,4759485,22199250,522937,7663077,957278,513782,7663077]⟩,⟨[fr49,fr1,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr54,fr79,fr88,fr83,fr87,fr81],[2,432056,9507920,25890425,58135033,7130991,40,19997087259,10000000000,4759485,22199250,522937,7663077,957278,513782,7663077]⟩,⟨[fr49,fr50,fr28,fr2,fr3,fr4,fr5,fr6,fr18,fr53,fr75,fr107,fr108,fr65,fr109,fr81],[1,3492339,7519291,28806048,3826964,20,1261621,9996163887,5000000000,216028,522937,3902832,478639,986747,256891,1249312]⟩,⟨[fr57,fr1,fr15,fr28,fr3,fr4,fr6,fr18,fr61,fr102,fr116,fr117,fr118,fr41,fr11,fr119],[4,864112,358375000,123670392,33281048,80,39984655548,20000000000,80344884,29609660,48625500,151170576,(-48625500),33822283,1914556,1027564]⟩,⟨[fr57,fr1,fr38,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr61,fr116,fr118,fr120,fr121,fr122],[12,2592336,5743668,6307748,101465156,263238272,4706416,240,119953966644,60000000000,72933108,61825728,(-61825728),11873099,3082692,11085956]⟩,⟨[fr57,fr1,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr61,fr116,fr118,fr124,fr11,fr125],[20,4320560,3122276,161717956,453511728,15234664,400,199945449652,100000000000,22171912,99383268,91956924,(-91956924),17940839,9572780,5137820]⟩,⟨[fr57,fr1,fr38,fr15,fr28,fr58,fr4,fr6,fr18,fr61,fr102,fr116,fr118,fr126,fr127,fr128],[4,864112,1914556,258531856,73748820,84608480,80,39984655548,20000000000,282842892,46250184,65266024,(-149874504),25502021,1027564,219138532]⟩,⟨[fr57,fr1,fr38,fr50,fr28,fr2,fr3,fr4,fr59,fr118,fr129,fr126,fr127,fr26,fr130,fr13],[36,7777008,17231004,171142560,211432916,1021673276,153115156,720,46033356,(-46033356),60088332,12378659,9248076,232854300,199148512,180000000000]⟩,⟨[fr57,fr1,fr38,fr50,fr20,fr2,fr4,fr6,fr18,fr118,fr129,fr126,fr127,fr26,fr130,fr131],[4,864112,1914556,19015840,10533044,130532048,80,39984655548,20000000000,45923568,108753252,(-7130991),1027564,122531244,107191588,45923568]⟩,⟨[fr57,fr1,fr38,fr50,fr15,fr28,fr3,fr4,fr17,fr18,fr61,fr118,fr126,fr127,fr132,fr133],[4,864112,1914556,564484492,650128000,250531052,130532048,80,19992327774,7672226,674439036,(-345672576),58135033,1027564,545468652,345672576]⟩,⟨[fr57,fr1,fr50,fr28,fr2,fr4,fr6,fr18,fr148,fr118,fr149,fr129,fr150,fr11,fr40,fr26],[12,2592336,26468404,106171572,391596144,240,119953966644,60000000000,30579116,91737348,46033356,111876580,(-21392973),5743668,3082692,77288736]⟩,⟨[fr57,fr1,fr50,fr28,fr2,fr4,fr17,fr118,fr149,fr129,fr150,fr11,fr40,fr31,fr32,fr33],[12,2592336,57047520,75592456,391596144,240,60000000000,30579116,107191588,111876580,(-21392973),5743668,3082692,(-136765076),30579116,46033356]⟩,⟨[fr57,fr38,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr116,fr118,fr153,fr154,fr125,fr26,fr155],[20,9572780,3122276,161717956,453511728,15234664,400,199923277740,100000000000,91956924,(-91956924),(-103703828),(-4320560),5137820,22171912,17940839]⟩,⟨[fr57,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr116,fr118,fr153,fr154,fr125,fr26,fr156,fr11],[20,3122276,161717956,453511728,15234664,400,199923277740,100000000000,91956924,(-91956924),(-103703828),(-4320560),5137820,22171912,17940839,9572780]⟩,⟨[fr57,fr38,fr50,fr28,fr2,fr4,fr59,fr148,fr118,fr149,fr153,fr154,fr125,fr26,fr157,fr13],[12,5743668,11123952,121516024,391596144,240,15344452,45923568,122426252,15344452,109284244,(-2592336),3082692,169355448,21392973,60000000000]⟩,⟨[fr57,fr38,fr50,fr20,fr2,fr4,fr17,fr18,fr118,fr153,fr154,fr125,fr26,fr157,fr169,fr170],[4,1914556,19015840,10533044,130532048,80,19992327774,7672226,45923568,107889140,(-864112),1027564,122531244,7130991,45923568,107191588]⟩,⟨[fr57,fr38,fr50,fr2,fr4,fr17,fr18,fr118,fr153,fr154,fr125,fr26,fr157,fr171,fr172,fr173],[12,5743668,116840410,391596144,240,59976983322,23016678,30579116,109284244,(-2592336),3082692,351794166,21392973,91392022,15799566,76612472]⟩,⟨[fr57,fr38,fr50,fr20,fr58,fr4,fr17,fr18,fr148,fr118,fr153,fr154,fr125,fr26,fr157,fr174],[12,5743668,3451726,262407894,23016678,240,59976983322,23016678,53595794,137770704,109284244,(-2592336),3082692,367593732,21392973,391596144]⟩,⟨[fr57,fr38,fr50,fr28,fr2,fr4,fr17,fr18,fr148,fr118,fr153,fr154,fr125,fr26,fr189,fr196],[2,957278,6607986,3433280,65266024,40,9996163887,3836113,2899934,8699802,13820870,(-432056),513782,57832342,14261982,7672226]⟩,⟨[fr57,fr38,fr50,fr28,fr2,fr3,fr4,fr17,fr118,fr153,fr154,fr125,fr31,fr32,fr33,fr155],[20,9572780,95079200,161717956,545468652,107191588,400,100000000000,(-91956924),(-103703828),(-4320560),5137820,22171912,(-91956924),76722260,17940839]⟩,⟨[fr57,fr50,fr28,fr2,fr3,fr4,fr17,fr118,fr153,fr154,fr125,fr31,fr32,fr33,fr156,fr11],[20,95079200,161717956,545468652,107191588,400,100000000000,(-91956924),(-103703828),(-4320560),5137820,22171912,(-91956924),76722260,17940839,9572780]⟩,⟨[fr57,fr38,fr50,fr28,fr2,fr4,fr17,fr118,fr149,fr153,fr154,fr125,fr31,fr32,fr33,fr157],[12,5743668,57047520,75592456,391596144,240,60000000000,30579116,107191588,109284244,(-2592336),3082692,(-136765076),30579116,46033356,21392973]⟩,⟨[fr57,fr38,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr116,fr118,fr197,fr198,fr125,fr199],[60,28718340,9366828,485153868,1360535184,45703992,1200,599836348956,300000000000,66515736,275870772,(-275870772),(-306790924),4320560,15413460,53822517]⟩,⟨[fr57,fr50,fr15,fr28,fr2,fr3,fr4,fr59,fr116,fr118,fr197,fr198,fr125,fr200,fr11,fr13],[60,86089088,10206524,485153868,1437257444,122426252,1200,76722260,199148512,(-275870772),(-306790924),4320560,15413460,53822517,28718340,300000000000]⟩,⟨[fr57,fr2,fr3,fr4,fr17,fr18,fr116,fr118,fr197,fr198,fr125,fr200,fr11,fr26,fr171,fr203],[6,185505588,5507082,120,29988491661,11508339,2392701,21396651,67288364,432056,1541346,(-6746595),2871834,152197734,23789352,49920411]⟩,⟨[fr57,fr50,fr2,fr4,fr17,fr18,fr148,fr116,fr118,fr197,fr198,fr125,fr200,fr11,fr26,fr204],[12,155036858,299529432,240,59976983322,23016678,15234664,46033356,(-329364),(-12607260),864112,3082692,1623705,5743668,236546094,53085786]⟩,⟨[fr57,fr15,fr28,fr2,fr3,fr4,fr17,fr18,fr102,fr118,fr197,fr198,fr125,fr200,fr11,fr205],[12,979831632,209252448,161758728,229837416,240,59976983322,23016678,218823252,(-275870772),(-502751420),864112,3082692,93525735,5743668,275870772]⟩,⟨[fr57,fr50,fr28,fr2,fr4,fr17,fr118,fr149,fr197,fr198,fr125,fr200,fr11,fr31,fr32,fr33],[12,57047520,75592456,391596144,240,60000000000,30579116,107191588,110148356,864112,3082692,(-21392973),5743668,(-136765076),30579116,46033356]⟩]
private theorem frk11:FQ.allOk 15 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr57,fr38,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr148,fr116,fr118,fr149,fr209,fr210,fr125],[6,2871834,10013468,47565162,158532750,5520624,120,59976983322,30000000000,2637943,15872349,(-7958520),12664953,1109638,1296168,1541346]⟩,⟨[fr214,fr38,fr215,fr50,fr28,fr51,fr2,fr3,fr4,fr6,fr18,fr53,fr54,fr55,fr56,fr216],[1,383907,2944,31098669,23404513,7813179,15384422,291353,20,9996401675,5000000000,138180,57765632,244161,30684654,26794976]⟩,⟨[fr214,fr1,fr38,fr215,fr50,fr20,fr51,fr2,fr4,fr6,fr18,fr52,fr55,fr203,fr96,fr217],[4,552720,1535628,11776,2821472,27955152,34748952,62703100,80,40083886400,20000000000,98279700,976644,14393300,14967424,291353]⟩,⟨[fr214,fr1,fr38,fr215,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr102,fr55,fr203,fr96,fr218],[4,552720,1535628,11776,48299648,51120116,11582984,80,40028792952,20000000000,43186252,8761512,976644,25976284,14967424,2604393]⟩,⟨[fr214,fr38,fr215,fr50,fr20,fr51,fr2,fr3,fr4,fr6,fr18,fr52,fr55,fr56,fr219,fr220],[1,383907,2944,4303693,3390463,7813179,15384422,291353,20,10019806188,5000000000,23404513,244161,3889678,(-4175680),(-138180)]⟩,⟨[fr214,fr38,fr215,fr50,fr20,fr51,fr2,fr3,fr4,fr6,fr18,fr52,fr55,fr56,fr206,fr207],[1,383907,2944,4303693,3390463,7813179,15384422,291353,20,10019806188,5000000000,23404513,244161,3889678,(-4129620),46060]⟩,⟨[fr214,fr38,fr215,fr50,fr20,fr51,fr2,fr3,fr4,fr6,fr18,fr52,fr55,fr56,fr221,fr210],[1,383907,2944,4303693,3390463,7813179,15384422,291353,20,10019806188,5000000000,23404513,244161,3889678,4037500,138180]⟩,⟨[fr214,fr38,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr53,fr54,fr39,fr44,fr224,fr56],[4,1535628,17214772,13561852,51120116,11582984,80,40037554464,20000000000,51947764,552720,37537864,325539,976644,11776,25976284]⟩,⟨[fr214,fr1,fr38,fr50,fr20,fr2,fr4,fr6,fr18,fr52,fr39,fr44,fr224,fr235,fr96,fr236],[4,552720,1535628,17214772,62704104,62703100,80,40083886400,20000000000,98279700,(-5465953),976644,11776,49142252,14967424,34748952]⟩,⟨[fr214,fr1,fr38,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr39,fr44,fr224,fr235,fr96,fr26],[4,552720,1535628,17214772,39538136,51120116,11582984,80,39985606700,20000000000,325539,976644,11776,25976284,14967424,51947764]⟩,⟨[fr214,fr1,fr38,fr50,fr20,fr2,fr4,fr17,fr39,fr44,fr224,fr96,fr240,fr31,fr33,fr241],[2,276360,767814,8607386,31352052,31351550,40,10000000000,3409805,488322,5888,7483712,7196650,49139850,7196650,24571126]⟩,⟨[fr214,fr38,fr215,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr53,fr64,fr39,fr44,fr65],[4,1535628,11776,17214772,39538136,51120116,11582984,80,40037554464,20000000000,51947764,552720,25976284,325539,976644,11561580]⟩,⟨[fr214,fr215,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr53,fr54,fr69,fr70,fr11,fr56],[4,11776,17214772,13561852,51120116,11582984,80,40037554464,20000000000,51947764,552720,37537864,2604393,976644,1535628,25976284]⟩,⟨[fr214,fr38,fr215,fr50,fr20,fr2,fr4,fr6,fr18,fr52,fr53,fr71,fr64,fr72,fr70,fr43],[4,1535628,11776,17193368,62639892,62681696,80,40083800784,20000000000,98194084,552720,21404,14414704,34663336,976644,8385183]⟩,⟨[fr214,fr38,fr215,fr50,fr20,fr2,fr4,fr6,fr18,fr52,fr53,fr71,fr64,fr72,fr73,fr40],[4,1535628,11776,17193368,62639892,62681696,80,40083800784,20000000000,98194084,552720,21404,14414704,34663336,5455251,976644]⟩,⟨[fr214,fr38,fr215,fr50,fr20,fr2,fr4,fr6,fr18,fr52,fr53,fr71,fr64,fr72,fr74,fr44],[4,1535628,11776,17193368,62639892,62681696,80,40083800784,20000000000,98194084,552720,21404,14414704,34663336,5455251,976644]⟩,⟨[fr214,fr1,fr20,fr16,fr249,fr2,fr4,fr6,fr18,fr213,fr79,fr96,fr97,fr250,fr87,fr26],[4,552720,10740380,3295559,5465953,62703100,80,40002821472,20000000000,17214772,651078,14967424,1535628,11776,976644,95675388]⟩,⟨[fr214,fr1,fr20,fr2,fr3,fr4,fr17,fr102,fr75,fr96,fr97,fr250,fr87,fr31,fr33,fr103],[1,138180,12074912,12780029,2895746,20,5000000000,2190378,325539,3741856,383907,2944,244161,10796563,3598325,6494071]⟩,⟨[fr214,fr1,fr38,fr215,fr14,fr20,fr2,fr3,fr4,fr6,fr18,fr96,fr120,fr121,fr123,fr26],[4,552720,1535628,11776,8761512,39538136,51120116,11582984,80,39985606700,20000000000,14967424,325539,976644,25976284,51947764]⟩,⟨[fr214,fr1,fr38,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr102,fr96,fr126,fr224,fr127,fr147],[4,552720,1535628,48299648,51120116,11582984,80,40028792952,20000000000,43186252,8761512,14967424,325539,11776,976644,25976284]⟩,⟨[fr214,fr1,fr38,fr215,fr50,fr20,fr2,fr4,fr6,fr18,fr52,fr149,fr151,fr96,fr44,fr152],[12,1658160,4606884,35328,31288664,83865456,188109300,240,120038228296,60000000000,81408196,53357726,10177826,85613576,2929932,16397859]⟩,⟨[fr214,fr38,fr215,fr50,fr20,fr2,fr4,fr17,fr18,fr219,fr220,fr125,fr157,fr26,fr170,fr278],[4,1535628,11776,17214772,62704104,62703100,80,19992803350,7196650,14414704,(-552720),976644,5465953,98279700,49142252,34748952]⟩,⟨[fr214,fr38,fr215,fr50,fr20,fr2,fr4,fr6,fr18,fr52,fr149,fr151,fr206,fr207,fr125,fr208],[12,4606884,35328,31288664,83865456,188109300,240,120038228296,60000000000,81408196,53357726,10177826,84508136,552720,2929932,16397859]⟩]
private theorem frk12:FQ.allOk 15 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr57,fr1,fr50,fr28,fr58,fr2,fr3,fr4,fr6,fr18,fr59,fr61,fr75,fr11,fr76,fr77,fr78],[20,4320560,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,99383268,71763356,9572780,22989231,5137820,22989231]⟩,⟨[fr57,fr1,fr50,fr28,fr58,fr2,fr3,fr4,fr6,fr18,fr59,fr61,fr75,fr82,fr83,fr84,fr78],[20,4320560,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,99383268,71763356,22989231,9572780,5137820,22989231]⟩,⟨[fr57,fr1,fr50,fr28,fr58,fr2,fr3,fr4,fr6,fr18,fr59,fr61,fr75,fr86,fr83,fr87,fr78],[20,4320560,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,99383268,71763356,22989231,9572780,5137820,22989231]⟩,⟨[fr57,fr50,fr28,fr58,fr2,fr3,fr4,fr6,fr18,fr59,fr60,fr75,fr11,fr104,fr105,fr106,fr78],[20,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,4320560,71763356,1997009,7575771,103703828,5137820,22989231]⟩,⟨[fr57,fr38,fr28,fr2,fr4,fr17,fr18,fr102,fr148,fr118,fr153,fr154,fr125,fr26,fr188,fr189,fr190],[10,4786390,15681313,326330120,200,49980819435,19180565,139585155,33680235,120221270,145826610,(-2160280),2568910,151061642,3836113,224754430,3836113]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr51,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr60,fr61,fr55,fr63],[1,383907,2944,4303693,7280141,33823,11494744,4181031,20,10012026832,5000000000,3956123,3889678,138180,4175680,244161,3889678]⟩,⟨[fr222,fr38,fr50,fr15,fr58,fr3,fr4,fr6,fr18,fr60,fr61,fr39,fr44,fr225,fr63,fr226,fr174],[6,2303442,25822158,103394858,42146776,62703602,120,59978410050,30000000000,829080,62671496,(-307279),1464966,17664,42146776,93840602,31351048]⟩,⟨[fr222,fr38,fr50,fr58,fr2,fr3,fr4,fr6,fr18,fr60,fr61,fr39,fr44,fr225,fr63,fr26,fr176],[20,7678140,86073860,77928852,375362408,83891204,400,199928033500,100000000000,2763600,83784184,14615837,4883220,58880,77928852,155833684,145738112]⟩,⟨[fr222,fr38,fr50,fr20,fr58,fr2,fr4,fr6,fr18,fr60,fr39,fr44,fr225,fr63,fr227,fr26,fr228],[4,1535628,17214772,62704104,7207352,62703100,80,39985606700,20000000000,552720,5023123,976644,11776,7207352,21404,98279700,41956304]⟩,⟨[fr222,fr38,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr39,fr44,fr225,fr63,fr153,fr154],[20,7678140,86073860,145738112,229624296,83891204,400,200239724888,100000000000,77904832,77928852,14615837,4883220,58880,77928852,(-83784184),(-2763600)]⟩,⟨[fr222,fr38,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr39,fr44,fr225,fr63,fr197,fr198],[20,7678140,86073860,145738112,229624296,83891204,400,200239724888,100000000000,77904832,77928852,14615837,4883220,58880,77928852,(-82862984),921200]⟩,⟨[fr222,fr38,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr39,fr44,fr225,fr63,fr209,fr210],[20,7678140,86073860,145738112,229624296,83891204,400,200239724888,100000000000,77904832,77928852,14615837,4883220,58880,77928852,81020584,2763600]⟩,⟨[fr222,fr223,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr60,fr61,fr69,fr70,fr11,fr63],[20,58880,86073860,145738112,229624296,83891204,400,200239724888,100000000000,77904832,77928852,2763600,83784184,33823,4883220,7678140,77928852]⟩,⟨[fr244,fr1,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr54,fr79,fr11,fr245,fr80,fr77,fr81],[2,276360,8607386,6455387,25885597,5465953,40,20018777232,10000000000,25973882,18492572,325539,767814,5888,6494071,488322,6494071]⟩,⟨[fr244,fr1,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr54,fr79,fr85,fr83,fr225,fr84,fr81],[2,276360,8607386,6455387,25885597,5465953,40,20018777232,10000000000,25973882,18492572,325539,6494071,767814,5888,488322,6494071]⟩,⟨[fr244,fr1,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr54,fr79,fr88,fr83,fr248,fr87,fr81],[2,276360,8607386,6455387,25885597,5465953,40,20018777232,10000000000,25973882,18492572,325539,6494071,767814,5888,488322,6494071]⟩,⟨[fr244,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr53,fr79,fr107,fr108,fr251,fr65,fr109,fr81],[2,8607386,14966193,25885597,5465953,40,20001755620,10000000000,8952270,276360,325539,8510806,767814,5888,1747320,488322,2238668]⟩,⟨[fr222,fr1,fr223,fr50,fr15,fr3,fr4,fr6,fr18,fr61,fr102,fr116,fr117,fr118,fr41,fr11,fr119],[4,552720,11776,2820468,61041996,11305500,80,39985606700,20000000000,36430176,11304496,25698800,50565148,(-25698800),13036197,1535628,976644]⟩,⟨[fr222,fr1,fr38,fr223,fr20,fr2,fr4,fr17,fr102,fr118,fr129,fr120,fr121,fr123,fr31,fr32,fr33],[4,552720,1535628,11776,129380536,62703100,80,20000000000,66676432,34748952,84465328,(-5465953),976644,83891204,31603268,34748952,14393300]⟩,⟨[fr222,fr1,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr61,fr116,fr118,fr124,fr11,fr245,fr125],[20,2763600,8145008,145738112,151695444,5962352,400,200083867184,100000000000,155833684,81020584,77928852,(-77928852),14615837,7678140,58880,4883220]⟩,⟨[fr222,fr1,fr38,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr61,fr116,fr118,fr126,fr225,fr127,fr26],[20,2763600,7678140,8145008,145738112,151695444,5962352,400,199928033500,100000000000,81020584,77928852,(-77928852),14615837,58880,4883220,155833684]⟩,⟨[fr222,fr1,fr223,fr50,fr20,fr2,fr4,fr17,fr118,fr149,fr129,fr150,fr11,fr40,fr31,fr32,fr33],[12,1658160,35328,51644316,104221108,188109300,240,60000000000,20355652,83891204,85613576,(-16397859),4606884,2929932,(-40725716),20355652,43179900]⟩,⟨[fr222,fr1,fr38,fr223,fr50,fr20,fr2,fr4,fr17,fr118,fr149,fr129,fr74,fr42,fr31,fr32,fr33],[12,1658160,4606884,35328,51644316,104221108,188109300,240,60000000000,20355652,83891204,85613576,16397859,2929932,(-40725716),20355652,43179900]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr116,fr118,fr153,fr154,fr125,fr155],[20,7678140,58880,8145008,145738112,151695444,5962352,400,200083867184,100000000000,155833684,77928852,(-77928852),(-83784184),(-2763600),4883220,14615837]⟩,⟨[fr222,fr223,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr116,fr118,fr153,fr154,fr125,fr156,fr11],[20,58880,8145008,145738112,151695444,5962352,400,200083867184,100000000000,155833684,77928852,(-77928852),(-83784184),(-2763600),4883220,14615837,7678140]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr58,fr2,fr4,fr59,fr148,fr118,fr153,fr154,fr125,fr157,fr26,fr13],[12,4606884,35328,9698714,62275506,7196650,188109300,240,14393300,41945602,104246856,83955416,(-1658160),2929932,16397859,280445800,60000000000]⟩,⟨[fr222,fr38,fr223,fr2,fr4,fr17,fr18,fr118,fr153,fr154,fr125,fr157,fr26,fr171,fr172,fr263,fr170],[4,1535628,11776,62703100,80,19992803350,7196650,76841384,168097472,(-552720),976644,35199407,66927648,45489332,31352052,118933816,91234684]⟩,⟨[fr222,fr38,fr223,fr20,fr58,fr2,fr4,fr17,fr18,fr118,fr153,fr154,fr125,fr26,fr172,fr266,fr30],[2,767814,5888,17964192,6945290,31351550,40,9996401675,3598325,(-251360),6704632,(-276360),488322,42445920,6693930,10931906,4780474]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr4,fr17,fr18,fr148,fr118,fr153,fr154,fr125,fr26,fr266,fr275],[6,2303442,17664,12182938,53138496,94054650,120,29989205025,10794975,13639220,40917660,48900496,(-829080),1464966,147419550,32795718,21589950]⟩,⟨[fr222,fr38,fr223,fr14,fr2,fr4,fr17,fr18,fr102,fr148,fr118,fr153,fr154,fr125,fr157,fr26,fr205],[12,4606884,35328,52576792,188109300,240,59978410050,21589950,2494344,63535552,147426756,83955416,(-1658160),2929932,16397859,292344756,43179900]⟩,⟨[fr222,fr38,fr223,fr20,fr2,fr4,fr17,fr102,fr118,fr153,fr154,fr125,fr157,fr31,fr32,fr33,fr283],[4,1535628,11776,129380536,62703100,80,20000000000,66676432,34748952,83912608,(-552720),976644,5465953,31603268,34748952,14393300,83891204]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr116,fr118,fr197,fr198,fr125,fr199],[20,7678140,58880,8145008,145738112,151695444,5962352,400,200083867184,100000000000,155833684,77928852,(-77928852),(-82862984),921200,4883220,14615837]⟩]
private theorem frk13:FQ.allOk 16 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr222,fr20,fr2,fr4,fr6,fr18,fr148,fr116,fr118,fr149,fr197,fr198,fr125,fr11,fr245,fr26,fr203],[4,27955152,40839288,80,39985606700,20000000000,3926653,10931906,848053,1105181,588438,184240,976644,1535628,11776,50131352,2356213]⟩,⟨[fr222,fr20,fr2,fr4,fr17,fr102,fr118,fr197,fr198,fr125,fr200,fr11,fr245,fr31,fr32,fr33,fr287],[4,129380536,62703100,80,20000000000,66676432,34748952,84096848,184240,976644,(-5465953),1535628,11776,31603268,34748952,14393300,83891204]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr118,fr209,fr210,fr125,fr288],[20,7678140,58880,86073860,145738112,229624296,83891204,400,200239724888,100000000000,77904832,77928852,(-77928852),81020584,2763600,4883220,14615837]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr58,fr2,fr4,fr6,fr18,fr148,fr116,fr118,fr210,fr125,fr289,fr26],[8,3071256,23552,2898577,52218701,3691603,82599412,160,79971213400,40000000000,10127573,21403394,5287722,1105440,1953288,230209,110945824]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr4,fr17,fr118,fr149,fr210,fr125,fr289,fr290,fr31,fr32,fr33],[4,1535628,11776,60021560,20471440,62703100,80,20000000000,(-7483712),42232664,552720,976644,5465953,42806788,(-70650956),(-7483712),14393300]⟩,⟨[fr222,fr38,fr223,fr20,fr2,fr4,fr6,fr18,fr52,fr59,fr102,fr118,fr210,fr125,fr289,fr291,fr292],[4,1535628,11776,87147872,62703100,80,40074410056,20000000000,66352220,7483712,24443768,(-7483712),552720,976644,5465953,41658540,42232664]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr118,fr210,fr125,fr293,fr294],[2,767814,5888,8607386,10522782,20936915,10414635,40,20007768372,10000000000,3739454,3741856,(-3741856),276360,488322,2474341,10127573]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr58,fr2,fr4,fr6,fr18,fr148,fr116,fr118,fr210,fr125,fr295,fr26],[8,3071256,23552,2898577,52218701,3691603,82599412,160,79971213400,40000000000,10127573,21403394,5287722,1105440,1953288,230209,110945824]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr4,fr17,fr118,fr149,fr210,fr125,fr295,fr296,fr31,fr32,fr33],[4,1535628,11776,60021560,20471440,62703100,80,20000000000,(-7483712),42232664,552720,976644,5465953,42806788,(-70650956),(-7483712),14393300]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr118,fr210,fr125,fr297,fr298],[12,4606884,35328,11134024,103646984,145876636,42232664,240,120127630816,60000000000,103457308,22451136,(-22451136),1658160,2929932,40510292,4718473]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr58,fr2,fr4,fr6,fr18,fr148,fr116,fr118,fr210,fr125,fr299,fr26],[8,3071256,23552,2898577,52218701,3691603,82599412,160,79971213400,40000000000,10127573,21403394,5287722,1105440,1953288,230209,110945824]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr4,fr17,fr118,fr149,fr210,fr125,fr299,fr300,fr31,fr32,fr33],[4,1535628,11776,60021560,20471440,62703100,80,20000000000,(-7483712),42232664,552720,976644,5465953,42806788,(-70650956),(-7483712),14393300]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr118,fr210,fr125,fr301,fr302],[12,4606884,35328,11134024,103646984,145876636,42232664,240,120127630816,60000000000,103457308,22451136,(-22451136),1658160,2929932,40510292,4718473]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr116,fr118,fr149,fr210,fr125,fr303,fr304],[16,6142512,47104,68849480,117211238,185552074,5390630,320,159942426800,80000000000,29934848,(-29934848),62954222,2210880,3906576,4201073,29925240]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr118,fr210,fr125,fr305,fr306],[12,4606884,35328,11134024,103646984,145876636,42232664,240,120127630816,60000000000,103457308,22451136,(-22451136),1658160,2929932,40510292,4718473]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr116,fr118,fr149,fr210,fr125,fr307,fr308],[16,6142512,47104,68849480,117211238,185552074,5390630,320,159942426800,80000000000,29934848,(-29934848),62954222,2210880,3906576,4201073,29925240]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr118,fr210,fr125,fr309,fr310],[12,4606884,35328,11134024,103646984,145876636,42232664,240,120127630816,60000000000,103457308,22451136,(-22451136),1658160,2929932,40510292,4718473]⟩,⟨[fr222,fr38,fr223,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr60,fr118,fr149,fr125,fr311],[8,3071256,23552,34429544,62484454,104417346,20988854,160,80028862608,40000000000,14405096,14414704,1105440,(-14414704),20946046,1953288,437479]⟩]
private theorem frk14:FQ.allOk 16 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr242,fr1,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr61,fr79,fr11,fr243,fr76,fr77,fr78],[20,2763600,86073860,116506438,258855970,54659530,400,200239724888,100000000000,77904832,77928852,81020584,29231674,7678140,58880,19482213,4883220,19482213]⟩,⟨[fr242,fr1,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr61,fr79,fr82,fr83,fr246,fr84,fr78],[20,2763600,86073860,116506438,258855970,54659530,400,200239724888,100000000000,77904832,77928852,81020584,29231674,19482213,7678140,58880,4883220,19482213]⟩,⟨[fr242,fr1,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr61,fr79,fr86,fr83,fr247,fr87,fr78],[20,2763600,86073860,116506438,258855970,54659530,400,200239724888,100000000000,77904832,77928852,81020584,29231674,19482213,7678140,58880,4883220,19482213]⟩,⟨[fr242,fr50,fr20,fr2,fr3,fr4,fr6,fr18,fr52,fr59,fr60,fr75,fr11,fr243,fr104,fr105,fr106,fr78],[20,86073860,145738112,229624296,83891204,400,200239724888,100000000000,77904832,77928852,2763600,58463348,2845587,58880,4832553,83784184,4883220,19482213]⟩,⟨[fr252,fr1,fr38,fr253,fr50,fr20,fr2,fr4,fr6,fr18,fr254,fr255,fr248,fr116,fr256,fr120,fr121,fr122],[8,1105440,3071256,23552,63206536,27128508,27126500,160,79971213400,40000000000,28781796,28781796,125908444,49139850,(-77921646),13638019,1953288,77916842]⟩,⟨[fr252,fr1,fr253,fr50,fr20,fr2,fr4,fr6,fr18,fr254,fr255,fr257,fr256,fr258,fr150,fr11,fr40,fr26],[12,1658160,35328,9698714,62275506,188109300,240,119956820100,60000000000,21589950,21589950,41945602,104246856,85613576,(-16397859),4606884,2929932,294839100]⟩,⟨[fr252,fr1,fr38,fr253,fr50,fr20,fr2,fr4,fr6,fr18,fr254,fr255,fr257,fr256,fr258,fr74,fr42,fr26],[12,1658160,4606884,35328,9698714,62275506,188109300,240,119956820100,60000000000,21589950,21589950,41945602,104246856,85613576,16397859,2929932,294839100]⟩,⟨[fr252,fr38,fr253,fr20,fr2,fr4,fr17,fr18,fr254,fr255,fr256,fr149,fr264,fr265,fr125,fr26,fr266,fr29],[2,767814,5888,24658122,31351550,40,9996401675,3598325,251360,251360,(-251360),6693930,6704632,(-276360),488322,22364130,10931906,8607386]⟩]
private theorem frk15:FQ.allOk 17 frc15=true:=by decide +kernel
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 0 ζ h.q.hc h.bi h.so h.cz re un ez ezr erz z0x0 z0x1 z0x3 d0x0
   ·rcases step53 r (0) with d1x0|d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 2 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 re un ezr z0x0 z0x1 z0x3 d1x0 d2x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 0 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ay ez erz z0x0 z0x1 z0x3 d0x1 d1x0 d2x0 d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 3 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut z0x0 z0x1 z0x3 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 4 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d1x0 d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 2 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 1 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 3 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 2 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 4 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm gr z0x0 z0x1 d0x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 5 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm gr her z0x0 z0x2 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 6 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 7 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hs hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 2 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 k (-1) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 0 h.q.hv.1 h.q.hs re ie hk d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 9 ζ h.q.hc h.bi h.so h.cz re un ut hk hs g0x0 wax0 wax2 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hk g0x0 wax0 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 11 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 3 ζ h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hk hL lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 6 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz re un ut cm hk rv lmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 7 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut hg la high.eq wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 12 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv ie g0x0 wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (22) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.cz un ut hg ie la high.eq wax0 wax2 d2x0
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz av high.eq g0x0 wax0 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut high.eq g0x0 wax0 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut hg high.eq wax0 wax2 d0x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 0 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d0x0 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 h.q.he.2 hg high.eq wax0 d0x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 13 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv ie g0x0 wax0 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 16 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut la high.eq g0x0 g0x1 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 17 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut la high.eq g0x0 g0x1 y d0x0 d1x0 d1x1
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 18 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz av lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0
      ·rcases step53 a (0) with d4x0|d4x0
       ·rcases step53 r (42) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.ha high.eq g0x0 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 19 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 20 ζ h.q.hL h.q.he.2 h.bi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d1x0 d2x1 d2x2 d4x0
     ·rcases step53 b (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 21 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d0x0 d2x1 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 k (44) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 d1x0 d4x0
       ·rcases step53 p (70) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 4 ζ h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 g0x1 y d0x0 d2x3 d4x0 d5x0
        ·rcases step53 r (43) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 h.q.hv.1 h.q.hv.2 ya ie lm g0x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 22 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d0x0 d4x0 d6x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 k (44) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 d1x0 d4x0
       ·rcases step53 p (70) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 4 ζ h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 g0x1 y d0x0 d2x3 d4x0 d5x0
        ·rcases step53 r (43) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 h.q.hv.1 h.q.hv.2 ya ie lm g0x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 22 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d0x0 d4x0 d6x0
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 23 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 24 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 25 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 26 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv la high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 27 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz av la high.eq g0x0 g0x1 y d0x0 d0x1 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 28 ζ h.bi h.so h.cz h.pay.pole.1 ut la high.eq g0x0 g0x1 y d0x0 d0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 29 ζ h.q.he.2 h.bi h.cz h.pay.pole.1 ut lm la high.eq g0x0 g0x1 y d0x0 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 30 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ie high.eq g0x0 g0x1 y d0x0 d0x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 30 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ie high.eq g0x0 g0x1 y d0x0 d0x1 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 31 ζ h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 16 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 0 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 17 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut ue ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut ue ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut ez kz kwz z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut cm hg z0x1 d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases splitMultiple53 hb0 (by decide) (-9) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz un ut uv z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie z0x1 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv z0x1 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv z0x1 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv z0x1 d0x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv av cm hg z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 7 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x0 z0x1 d0x0 d1x0
    ·rcases step53 r (36) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (14) with d4x0|d4x0
       ·rcases step53 b (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 6 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.so h.cz un ut cm hg z0x0 z0x1 d0x0 d1x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 7 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.so h.cz un ut cm hg z0x0 z0x1 d0x0 d1x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz un ut cm z0x0 z0x1 d0x0 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 hg z0x0 d1x0 d2x0 d3x1 d3x3
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases step53 w (28) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv z0x0 z0x1 d0x0 d2x0 d3x0 d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut z0x0 z0x1 d0x0 d2x0 d3x0 d5x0
        ·rcases step53 k (16) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 d4x0 d5x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d3x0 d4x0 d5x0 d5x5 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 9 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 d0x0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 10 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 d0x0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 11 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 d0x0 d1x0 d3x0 d3x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm gr z0x0 z0x1 d0x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 12 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x0 z0x2 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 12 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hg z0x0 z0x2 d0x1 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 16 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.cz un ut ue hs g0x0 wax0 wax1 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 17 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 3 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hk hL hX lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 16 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 17 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn ya hg la high.eq wax0 wax1 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut g0x0 wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x0 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut hg la high.eq wax0 wax1 wax2 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 h.q.he.2 hg high.eq wax0 d0x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 19 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv ie g0x0 wax0 wax1 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn ya lm high.eq g0x0 wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn ya lm high.eq g0x0 wax0 y7 d0x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x5
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 23 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 24 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 25 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz av lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0
     ·rcases step53 k (45) with d3x0|d3x0
      ·rcases step53 r (42) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 26 ζ h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d1x0 d2x1 d2x2 d3x0 d4x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 7 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut yn ya high.eq high.w2 g0x0 g0x1 y d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 27 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d1x0 d2x2 d3x0 d4x0
     ·rcases step53 k (45) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 4 h.q.he.2 lm high.eq g0x0 d0x0 d1x0 d2x1 d3x0
      ·rcases step53 p (32) with d4x0|d4x0
       ·rcases step53 w (85) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 1 h.q.he.2 high.eq g0x0 d0x0 d1x0 d2x2 d2x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d1x0 d3x0 d5x0
       ·rcases step53 r (42) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 2 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d2x1 d5x0
        ·rcases step53 w (85) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 21 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut g0x0 g0x1 y d0x0 d1x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d1x0 d3x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 29 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 29 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x1
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x4 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 3 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 30 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x5 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 4 h.q.he.2 h.q.hi high.w2 d1x0 d1x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 5 ie high.w2 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 5 ie high.w2 d1x0 d1x1 d2x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv la high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 0 ζ h.q.hi h.bi h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y d0x1 d0x2 d1x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (32) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 4 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 1 ζ h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases splitMultiple53 hb0 (by decide) (21) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x0 g0x1 y d0x0
   ·rcases splitGap53 h.q.hp (by decide) (44) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz un ut lm la high.eq g0x1 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x1 y d0x0 d1x0 d2x0 d2x1 d2x5
    ·rcases splitMultiple53 hb0 (by decide) (22) with d2x0|d2x0
     ·rcases step53 w (176) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 5 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv av ie high.eq g0x1 y d0x0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x1 y d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (46) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz un ut lm la high.eq g0x1 y d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x1 y d2x0 d3x0 d4x0 d4x1 d4x5
      ·rcases splitMultiple53 hb0 (by decide) (23) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x1 y d3x0 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (48) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz un ut lm la high.eq g0x1 y d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x1 y d4x0 d5x0 d6x0 d6x1 d6x5
        ·rcases splitMultiple53 hb0 (by decide) (24) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x1 y d5x0 d6x0
         ·rcases splitGap53 h.q.hp (by decide) (50) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut la high.eq high.w2 g0x1 y d6x0 d7x0
          ·rcases splitMultiple53 hb0 (by decide) (25) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x1 y d7x0 d8x0
           ·rcases splitGap53 h.q.hp (by decide) (52) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut la high.eq high.w2 g0x1 y d8x0 d9x0
            ·rcases splitMultiple53 hb0 (by decide) (26) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x1 y d9x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm high.eq high.w2 y d10x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
