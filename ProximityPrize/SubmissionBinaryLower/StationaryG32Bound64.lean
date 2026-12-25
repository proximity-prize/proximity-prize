import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option linter.all false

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
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr99,fr100,fr101],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr66,fr67],[1,1]⟩]
private theorem frk1:FQ.allOk 3 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr158,fr2,fr26,fr175,fr176],[3,2,1,1,2]⟩]
private theorem frk2:FQ.allOk 4 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr163,fr164,fr165,fr166,fr167,fr168],[2,(-1),(-2),1,1,4]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr89,fr90,fr91,fr92,fr93,fr94,fr95],[6,1,6,6,(-7),5,11]⟩,⟨[fr140,fr141,fr142,fr143,fr144,fr145,fr146],[10,12,(-6),1,10,(-6),2]⟩,⟨[fr158,fr89,fr159,fr16,fr160,fr161,fr162],[5,3,3,3,1,(-4),6]⟩,⟨[fr158,fr89,fr159,fr16,fr160,fr201,fr202],[5,3,3,3,1,(-4),6]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr89,fr159,fr191,fr178,fr192,fr193,fr194,fr195],[3,2,3,1,1,(-4),3,6]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr15,fr28,fr14,fr89,fr110,fr111,fr112,fr113,fr114],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr15,fr28,fr14,fr89,fr110,fr111,fr112,fr113,fr115],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr89,fr177,fr178,fr179,fr180,fr181,fr182],[3,1,3,1,2,2,1]⟩,⟨[fr89,fr159,fr92,fr183,fr184,fr185,fr186,fr187],[12,8,4,4,12,8,3,12]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr94,fr15,fr89,fr134,fr135,fr136,fr137,fr138,fr139],[7,5,2,2,6,(-3),1,1,3]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[1,216028,29683602,2949410,20,2949710,3835513,5898221,3835813,2632662,(-1232171),478639,256891,5000000000]⟩,⟨[fr0,fr1,fr14,fr15,fr16,fr3,fr4,fr17,fr18,fr7,fr10,fr11,fr12,fr19],[2,432056,94632714,325064000,72938250,65266024,40,9996163887,3836113,125265526,(-56566222),957278,513782,172836288]⟩,⟨[fr0,fr1,fr20,fr2,fr4,fr17,fr5,fr6,fr8,fr10,fr11,fr12,fr21,fr22],[2,432056,5266522,65266024,40,10000000000,1,53593396,30632811,8699802,957278,513782,22960586,22961784]⟩,⟨[fr0,fr1,fr28,fr2,fr3,fr4,fr17,fr18,fr10,fr11,fr12,fr25,fr26,fr29],[2,432056,10041334,57612096,7653928,40,9996163887,3836113,1045874,957278,513782,15326154,20608576,30632812]⟩,⟨[fr0,fr1,fr15,fr2,fr4,fr17,fr18,fr7,fr9,fr10,fr11,fr12,fr25,fr30],[2,432056,2353208,65266024,40,9996163887,3836113,17695262,22961784,(-14261982),957278,513782,7672226,10024234]⟩,⟨[fr0,fr1,fr38,fr15,fr28,fr16,fr2,fr4,fr5,fr6,fr18,fr9,fr39,fr40],[4,864112,1914556,4706416,35390524,2396,130532048,80,15342056,39984655548,20000000000,45923568,(-7130991),1027564]⟩,⟨[fr0,fr1,fr38,fr15,fr28,fr16,fr2,fr4,fr5,fr6,fr18,fr9,fr41,fr42],[4,864112,1914556,4706416,35390524,2396,130532048,80,15342056,39984655548,20000000000,45923568,(-7130991),1027564]⟩,⟨[fr0,fr1,fr38,fr15,fr28,fr16,fr2,fr4,fr5,fr6,fr18,fr9,fr43,fr44],[4,864112,1914556,4706416,35390524,2396,130532048,80,15342056,39984655548,20000000000,45923568,7130991,1027564]⟩,⟨[fr0,fr1,fr38,fr20,fr2,fr3,fr4,fr6,fr18,fr7,fr45,fr46,fr47,fr48],[2,432056,957278,5265324,57620645,7645379,40,19992327774,10000000000,30632812,25647,15317605,2551661,513782]⟩]
private theorem frk8:FQ.allOk 13 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr20,fr2,fr4,fr17,fr10,fr11,fr12,fr24,fr31,fr32,fr33,fr34,fr35],[1,216028,2633261,32633012,20,5000000000,(-18611883),478639,256891,11480892,30632811,11480892,3836113,15316406,26797897]⟩,⟨[fr0,fr1,fr28,fr2,fr3,fr4,fr17,fr18,fr7,fr9,fr10,fr11,fr12,fr36,fr37],[6,1296168,20659870,193444864,2353208,120,29988491661,11508339,30072708,61825728,12660242,2871834,1541346,50739772,25369886]⟩,⟨[fr49,fr38,fr50,fr28,fr51,fr2,fr3,fr4,fr6,fr18,fr52,fr53,fr54,fr55,fr56],[1,478639,4753960,12683744,7679265,31365803,1267209,20,10009044118,5000000000,12880231,216028,6196143,256891,5103322]⟩,⟨[fr49,fr38,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr53,fr54,fr39,fr44,fr56],[4,1914556,19015840,50734976,115224192,15307856,80,39995220392,20000000000,10564844,864112,45262612,522937,1027564,30652308]⟩,⟨[fr49,fr38,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr53,fr64,fr39,fr44,fr65],[4,1914556,19015840,20082668,115224192,15307856,80,40025872700,20000000000,41217152,864112,30652308,522937,1027564,14610304]⟩,⟨[fr49,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr53,fr64,fr68,fr69,fr70,fr11],[4,4405536,20082668,115224192,15307856,80,40025872700,20000000000,41217152,864112,16042004,14610304,2559755,1027564,1914556]⟩,⟨[fr49,fr38,fr50,fr20,fr2,fr4,fr6,fr18,fr52,fr53,fr71,fr64,fr72,fr70,fr43],[4,1914556,18318288,8440388,129834496,80,40104396584,20000000000,119741036,864112,697552,16042004,43133360,1027564,9864907]⟩,⟨[fr49,fr38,fr50,fr20,fr2,fr4,fr6,fr18,fr52,fr53,fr71,fr64,fr72,fr73,fr40],[4,1914556,18318288,8440388,129834496,80,40104396584,20000000000,119741036,864112,697552,16042004,43133360,6782215,1027564]⟩,⟨[fr49,fr38,fr50,fr20,fr2,fr4,fr6,fr18,fr52,fr53,fr71,fr64,fr72,fr74,fr44],[4,1914556,18318288,8440388,129834496,80,40104396584,20000000000,119741036,864112,697552,16042004,43133360,6782215,1027564]⟩,⟨[fr49,fr1,fr2,fr3,fr4,fr5,fr6,fr18,fr75,fr79,fr96,fr97,fr87,fr26,fr22],[1,216028,32512732,120280,20,4753960,9996163887,5000000000,1836920,797567,4226529,478639,256891,26961423,8727351]⟩,⟨[fr49,fr1,fr50,fr15,fr28,fr2,fr3,fr4,fr6,fr18,fr75,fr96,fr97,fr87,fr98],[2,432056,9507920,25369886,25367488,49949019,15317005,40,19992327774,10000000000,16372028,8453058,957278,513782,22989231]⟩,⟨[fr49,fr1,fr28,fr2,fr3,fr4,fr17,fr102,fr75,fr96,fr97,fr87,fr31,fr33,fr103],[1,216028,2111550,28806048,3826964,20,5000000000,2909117,522937,4226529,478639,256891,10304288,3836113,7663077]⟩,⟨[fr49,fr1,fr38,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr102,fr96,fr120,fr121,fr123],[4,864112,1914556,8446200,115224192,15307856,80,40025872700,20000000000,41217152,11636468,16906116,522937,1027564,30652308]⟩,⟨[fr49,fr1,fr38,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr102,fr96,fr126,fr127,fr147],[4,864112,1914556,8446200,115224192,15307856,80,40025872700,20000000000,41217152,11636468,16906116,522937,1027564,30652308]⟩,⟨[fr49,fr1,fr38,fr50,fr28,fr2,fr4,fr6,fr18,fr52,fr149,fr151,fr96,fr74,fr42],[12,2592336,5743668,26468404,106171572,391596144,240,119970097148,60000000000,16130504,61322914,15289558,111876580,21392973,3082692]⟩,⟨[fr49,fr1,fr38,fr50,fr28,fr2,fr4,fr6,fr18,fr52,fr149,fr151,fr96,fr44,fr152],[12,2592336,5743668,26468404,106171572,391596144,240,119970097148,60000000000,16130504,61322914,15289558,111876580,3082692,21392973]⟩,⟨[fr49,fr38,fr50,fr28,fr2,fr4,fr6,fr18,fr52,fr149,fr151,fr206,fr207,fr125,fr208],[12,5743668,26468404,106171572,391596144,240,119970097148,60000000000,16130504,61322914,15289558,110148356,864112,3082692,21392973]⟩]
private theorem frk9:FQ.allOk 14 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr2,fr4,fr17,fr18,fr23,fr7,fr9,fr10,fr11,fr12,fr24,fr25,fr26,fr27],[2,432056,65266024,40,9996163887,3836113,5012117,12683145,17949667,(-19274099),957278,513782,5012117,17696460,12683143,5012117]⟩,⟨[fr57,fr38,fr50,fr28,fr58,fr2,fr3,fr4,fr6,fr18,fr59,fr60,fr61,fr62,fr55,fr63],[20,9572780,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,4320560,103703828,2527379,5137820,91956924]⟩,⟨[fr57,fr38,fr50,fr28,fr58,fr2,fr3,fr4,fr6,fr18,fr59,fr60,fr61,fr39,fr44,fr63],[20,9572780,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,4320560,103703828,17940839,5137820,91956924]⟩,⟨[fr49,fr1,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr54,fr79,fr11,fr80,fr77,fr81],[2,432056,9507920,25890425,58135033,7130991,40,19997087259,10000000000,4759485,22199250,522937,957278,7663077,513782,7663077]⟩,⟨[fr49,fr1,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr54,fr79,fr85,fr83,fr84,fr81],[2,432056,9507920,25890425,58135033,7130991,40,19997087259,10000000000,4759485,22199250,522937,7663077,957278,513782,7663077]⟩,⟨[fr49,fr1,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr54,fr79,fr88,fr83,fr87,fr81],[2,432056,9507920,25890425,58135033,7130991,40,19997087259,10000000000,4759485,22199250,522937,7663077,957278,513782,7663077]⟩,⟨[fr49,fr50,fr28,fr2,fr3,fr4,fr5,fr6,fr18,fr53,fr75,fr107,fr108,fr65,fr109,fr81],[1,3492339,7519291,28806048,3826964,20,1261621,9996163887,5000000000,216028,522937,3902832,478639,986747,256891,1249312]⟩,⟨[fr57,fr1,fr15,fr28,fr3,fr4,fr6,fr18,fr61,fr102,fr116,fr117,fr118,fr41,fr11,fr119],[4,864112,358375000,123670392,33281048,80,39984655548,20000000000,80344884,29609660,48625500,151170576,(-48625500),33822283,1914556,1027564]⟩,⟨[fr57,fr1,fr38,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr61,fr116,fr118,fr120,fr121,fr122],[12,2592336,5743668,6307748,101465156,263238272,4706416,240,119953966644,60000000000,72933108,61825728,(-61825728),11873099,3082692,11085956]⟩,⟨[fr57,fr1,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr61,fr116,fr118,fr124,fr11,fr125],[20,4320560,3122276,161717956,453511728,15234664,400,199945449652,100000000000,22171912,99383268,91956924,(-91956924),17940839,9572780,5137820]⟩,⟨[fr57,fr1,fr38,fr15,fr28,fr58,fr4,fr6,fr18,fr61,fr102,fr116,fr118,fr126,fr127,fr128],[4,864112,1914556,258531856,73748820,84608480,80,39984655548,20000000000,282842892,46250184,65266024,(-149874504),25502021,1027564,219138532]⟩,⟨[fr57,fr1,fr38,fr50,fr28,fr2,fr3,fr4,fr59,fr118,fr129,fr126,fr127,fr26,fr130,fr13],[36,7777008,17231004,171142560,211432916,1021673276,153115156,720,46033356,(-46033356),60088332,12378659,9248076,232854300,199148512,180000000000]⟩,⟨[fr57,fr1,fr38,fr50,fr20,fr2,fr4,fr6,fr18,fr118,fr129,fr126,fr127,fr26,fr130,fr131],[4,864112,1914556,19015840,10533044,130532048,80,39984655548,20000000000,45923568,108753252,(-7130991),1027564,122531244,107191588,45923568]⟩,⟨[fr57,fr1,fr38,fr50,fr15,fr28,fr3,fr4,fr17,fr18,fr61,fr118,fr126,fr127,fr132,fr133],[4,864112,1914556,564484492,650128000,250531052,130532048,80,19992327774,7672226,674439036,(-345672576),58135033,1027564,545468652,345672576]⟩,⟨[fr57,fr1,fr50,fr28,fr2,fr4,fr6,fr18,fr148,fr118,fr149,fr129,fr150,fr11,fr40,fr26],[12,2592336,26468404,106171572,391596144,240,119953966644,60000000000,30579116,91737348,46033356,111876580,(-21392973),5743668,3082692,77288736]⟩,⟨[fr57,fr1,fr50,fr28,fr2,fr4,fr17,fr118,fr149,fr129,fr150,fr11,fr40,fr31,fr32,fr33],[12,2592336,57047520,75592456,391596144,240,60000000000,30579116,107191588,111876580,(-21392973),5743668,3082692,(-136765076),30579116,46033356]⟩,⟨[fr57,fr38,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr116,fr118,fr153,fr154,fr125,fr26,fr155],[20,9572780,3122276,161717956,453511728,15234664,400,199923277740,100000000000,91956924,(-91956924),(-103703828),(-4320560),5137820,22171912,17940839]⟩,⟨[fr57,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr116,fr118,fr153,fr154,fr125,fr26,fr156,fr11],[20,3122276,161717956,453511728,15234664,400,199923277740,100000000000,91956924,(-91956924),(-103703828),(-4320560),5137820,22171912,17940839,9572780]⟩,⟨[fr57,fr38,fr50,fr28,fr2,fr4,fr59,fr148,fr118,fr149,fr153,fr154,fr125,fr26,fr157,fr13],[12,5743668,11123952,121516024,391596144,240,15344452,45923568,122426252,15344452,109284244,(-2592336),3082692,169355448,21392973,60000000000]⟩,⟨[fr57,fr38,fr50,fr20,fr2,fr4,fr17,fr18,fr118,fr153,fr154,fr125,fr26,fr157,fr169,fr170],[4,1914556,19015840,10533044,130532048,80,19992327774,7672226,45923568,107889140,(-864112),1027564,122531244,7130991,45923568,107191588]⟩,⟨[fr57,fr38,fr50,fr2,fr4,fr17,fr18,fr118,fr153,fr154,fr125,fr26,fr157,fr171,fr172,fr173],[12,5743668,116840410,391596144,240,59976983322,23016678,30579116,109284244,(-2592336),3082692,351794166,21392973,91392022,15799566,76612472]⟩,⟨[fr57,fr38,fr50,fr20,fr58,fr4,fr17,fr18,fr148,fr118,fr153,fr154,fr125,fr26,fr157,fr174],[12,5743668,3451726,262407894,23016678,240,59976983322,23016678,53595794,137770704,109284244,(-2592336),3082692,367593732,21392973,391596144]⟩,⟨[fr57,fr38,fr50,fr28,fr2,fr4,fr17,fr18,fr148,fr118,fr153,fr154,fr125,fr26,fr189,fr196],[2,957278,6607986,3433280,65266024,40,9996163887,3836113,2899934,8699802,13820870,(-432056),513782,57832342,14261982,7672226]⟩,⟨[fr57,fr38,fr50,fr28,fr2,fr3,fr4,fr17,fr118,fr153,fr154,fr125,fr31,fr32,fr33,fr155],[20,9572780,95079200,161717956,545468652,107191588,400,100000000000,(-91956924),(-103703828),(-4320560),5137820,22171912,(-91956924),76722260,17940839]⟩,⟨[fr57,fr50,fr28,fr2,fr3,fr4,fr17,fr118,fr153,fr154,fr125,fr31,fr32,fr33,fr156,fr11],[20,95079200,161717956,545468652,107191588,400,100000000000,(-91956924),(-103703828),(-4320560),5137820,22171912,(-91956924),76722260,17940839,9572780]⟩,⟨[fr57,fr38,fr50,fr28,fr2,fr4,fr17,fr118,fr149,fr153,fr154,fr125,fr31,fr32,fr33,fr157],[12,5743668,57047520,75592456,391596144,240,60000000000,30579116,107191588,109284244,(-2592336),3082692,(-136765076),30579116,46033356,21392973]⟩,⟨[fr57,fr38,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr52,fr116,fr118,fr197,fr198,fr125,fr199],[60,28718340,9366828,485153868,1360535184,45703992,1200,599836348956,300000000000,66515736,275870772,(-275870772),(-306790924),4320560,15413460,53822517]⟩,⟨[fr57,fr50,fr15,fr28,fr2,fr3,fr4,fr59,fr116,fr118,fr197,fr198,fr125,fr200,fr11,fr13],[60,86089088,10206524,485153868,1437257444,122426252,1200,76722260,199148512,(-275870772),(-306790924),4320560,15413460,53822517,28718340,300000000000]⟩,⟨[fr57,fr2,fr3,fr4,fr17,fr18,fr116,fr118,fr197,fr198,fr125,fr200,fr11,fr26,fr171,fr203],[6,185505588,5507082,120,29988491661,11508339,2392701,21396651,67288364,432056,1541346,(-6746595),2871834,152197734,23789352,49920411]⟩,⟨[fr57,fr50,fr2,fr4,fr17,fr18,fr148,fr116,fr118,fr197,fr198,fr125,fr200,fr11,fr26,fr204],[12,155036858,299529432,240,59976983322,23016678,15234664,46033356,(-329364),(-12607260),864112,3082692,1623705,5743668,236546094,53085786]⟩,⟨[fr57,fr15,fr28,fr2,fr3,fr4,fr17,fr18,fr102,fr118,fr197,fr198,fr125,fr200,fr11,fr205],[12,979831632,209252448,161758728,229837416,240,59976983322,23016678,218823252,(-275870772),(-502751420),864112,3082692,93525735,5743668,275870772]⟩,⟨[fr57,fr50,fr28,fr2,fr4,fr17,fr118,fr149,fr197,fr198,fr125,fr200,fr11,fr31,fr32,fr33],[12,57047520,75592456,391596144,240,60000000000,30579116,107191588,110148356,864112,3082692,(-21392973),5743668,(-136765076),30579116,46033356]⟩]
private theorem frk10:FQ.allOk 15 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr57,fr38,fr50,fr28,fr2,fr3,fr4,fr6,fr18,fr148,fr116,fr118,fr149,fr209,fr210,fr125],[6,2871834,10013468,47565162,158532750,5520624,120,59976983322,30000000000,2637943,15872349,(-7958520),12664953,1109638,1296168,1541346]⟩]
private theorem frk11:FQ.allOk 15 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr57,fr1,fr50,fr28,fr58,fr2,fr3,fr4,fr6,fr18,fr59,fr61,fr75,fr11,fr76,fr77,fr78],[20,4320560,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,99383268,71763356,9572780,22989231,5137820,22989231]⟩,⟨[fr57,fr1,fr50,fr28,fr58,fr2,fr3,fr4,fr6,fr18,fr59,fr61,fr75,fr82,fr83,fr84,fr78],[20,4320560,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,99383268,71763356,22989231,9572780,5137820,22989231]⟩,⟨[fr57,fr1,fr50,fr28,fr58,fr2,fr3,fr4,fr6,fr18,fr59,fr61,fr75,fr86,fr83,fr87,fr78],[20,4320560,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,99383268,71763356,22989231,9572780,5137820,22989231]⟩,⟨[fr57,fr50,fr28,fr58,fr2,fr3,fr4,fr6,fr18,fr59,fr60,fr75,fr11,fr104,fr105,fr106,fr78],[20,95079200,161717956,69785012,545468652,107191588,400,199989793476,100000000000,22171912,4320560,71763356,1997009,7575771,103703828,5137820,22989231]⟩,⟨[fr57,fr38,fr28,fr2,fr4,fr17,fr18,fr102,fr148,fr118,fr153,fr154,fr125,fr26,fr188,fr189,fr190],[10,4786390,15681313,326330120,200,49980819435,19180565,139585155,33680235,120221270,145826610,(-2160280),2568910,151061642,3836113,224754430,3836113]⟩]
private theorem frk12:FQ.allOk 16 frc12=true:=by decide +kernel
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 0 ζ h.q.hc h.bi h.so h.cz re un ez ezr erz z0x0 z0x1 z0x3 d0x0
   ·rcases step53 r (0) with d1x0|d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 2 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 re un ezr z0x0 z0x1 z0x3 d1x0 d2x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 0 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ay ez erz z0x0 z0x1 z0x3 d0x1 d1x0 d2x0 d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 3 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut z0x0 z0x1 z0x3 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d1x0 d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 1 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 2 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 1 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 3 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 2 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 4 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm gr z0x0 z0x1 d0x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk1 0 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 5 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm gr her z0x0 z0x2 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 6 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 7 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hs hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 2 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 k (-1) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.hv.1 h.q.hs re ie hk d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 9 ζ h.q.hc h.bi h.so h.cz re un ut hk hs g0x0 wax0 wax2 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hk g0x0 wax0 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 11 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 3 ζ h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hk hL lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 6 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz re un ut cm hk rv lmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 7 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut hg la high.eq wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 12 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv ie g0x0 wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (22) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.cz un ut hg ie la high.eq wax0 wax2 d2x0
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz av high.eq g0x0 wax0 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut high.eq g0x0 wax0 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut hg high.eq wax0 wax2 d0x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d0x0 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 hg high.eq wax0 d0x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 13 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv ie g0x0 wax0 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 16 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut la high.eq g0x0 g0x1 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 17 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut la high.eq g0x0 g0x1 y d0x0 d1x0 d1x1
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 18 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz av lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0
      ·rcases step53 a (0) with d4x0|d4x0
       ·rcases step53 r (42) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.ha high.eq g0x0 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 19 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 20 ζ h.q.hL h.q.he.2 h.bi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d1x0 d2x1 d2x2 d4x0
     ·rcases step53 b (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 21 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 0 h.q.he.2 h.bi d0x0 d2x1 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 k (44) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 d1x0 d4x0
       ·rcases step53 p (70) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 4 ζ h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 g0x1 y d0x0 d2x3 d4x0 d5x0
        ·rcases step53 r (43) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.hv.1 h.q.hv.2 ya ie lm g0x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 22 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d0x0 d4x0 d6x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 k (44) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 d1x0 d4x0
       ·rcases step53 p (70) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 4 ζ h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 g0x1 y d0x0 d2x3 d4x0 d5x0
        ·rcases step53 r (43) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.hv.1 h.q.hv.2 ya ie lm g0x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 22 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d0x0 d4x0 d6x0
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 23 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 24 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 25 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 26 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv la high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 27 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz av la high.eq g0x0 g0x1 y d0x0 d0x1 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 28 ζ h.bi h.so h.cz h.pay.pole.1 ut la high.eq g0x0 g0x1 y d0x0 d0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 29 ζ h.q.he.2 h.bi h.cz h.pay.pole.1 ut lm la high.eq g0x0 g0x1 y d0x0 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 30 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ie high.eq g0x0 g0x1 y d0x0 d0x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 30 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ie high.eq g0x0 g0x1 y d0x0 d0x1 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 31 ζ h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 16 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 0 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
