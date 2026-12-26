import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 9274189124 (.sub (.v 0) (.v 1))) (.mul 8877626426 (.v 1))) (.mul (-9208833394) (.v 2))) (.mul 3741669314 (.v 3))) (.mul 3925624404 (.sub (.v 4) (.v 5)))) (.mul (-3127236532) (.v 6))) (.mul (-797185610) (.sub (.v 7) (.v 5)))) (.mul 2299136591 (.v 8))) (.mul 312698181 (.v 9))) (.mul 1103587684 (.v 10))) (.mul 199693090 (.v 11))) (.mul 183930928 (.v 12))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr2:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr4:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 14))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.sub (.v 13) (.v 14)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr15:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fr16:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr17:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fr18:FQ.R:=.le (.v 13) (.v 10)
private noncomputable def fr19:FQ.R:=.le (.mul (-6) (.v 13)) (.v 12)
private noncomputable def fr20:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr21:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr22:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr23:FQ.R:=.le (.neg (.v 13)) (.v 11)
private noncomputable def fr24:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 13)
private noncomputable def fr25:FQ.R:=.le (.mul (-4) (.v 13)) (.v 12)
private noncomputable def fr26:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr27:FQ.R:=.le (.mul 2 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr28:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr29:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr30:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr31:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr32:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def fr33:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr34:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr35:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr36:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr37:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 7))
private noncomputable def fr38:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fr39:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr40:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr41:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr42:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 13))
private noncomputable def fr43:FQ.R:=.le (.add (.mul (-6) (.v 13)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fr44:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 9274189124 (.sub (.v 0) (.v 1))) (.mul 8877626426 (.v 1))) (.mul (-9208833394) (.v 2))) (.mul 3741669314 (.v 3))) (.mul 3925624404 (.sub (.v 4) (.v 5)))) (.mul (-3127236532) (.v 6))) (.mul (-797185610) (.sub (.v 7) (.v 5)))) (.mul 2299136591 (.v 8))) (.mul 312698181 (.v 9))) (.mul (-3557734147) (.v 14))) (.mul 1103587684 (.v 10))) (.mul 199693090 (.v 11))) (.mul 183930928 (.v 12))) (.k 0)
private noncomputable def fr45:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr46:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr47:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr48:FQ.R:=.le (.add (.v 13) (.v 6)) (.v 4)
private noncomputable def fr49:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr50:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 9274189124 (.sub (.v 0) (.v 1))) (.mul 8877626426 (.v 1))) (.mul (-9208833394) (.v 2))) (.mul 3741669314 (.v 3))) (.mul 3925624404 (.sub (.v 4) (.v 5)))) (.mul (-3127236532) (.v 6))) (.mul (-797185610) (.sub (.v 7) (.v 5)))) (.mul 2299136591 (.v 8))) (.mul 312698181 (.v 9))) (.mul (-3557734147) (.v 15))) (.mul 1103587684 (.v 10))) (.mul 199693090 (.v 11))) (.mul 183930928 (.v 12))) (.k 0)
private noncomputable def fr51:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr52:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr53:FQ.R:=.le (.sub (.v 15) (.v 13)) (.v 8)
private noncomputable def fr54:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr55:FQ.R:=.le (.sub (.v 14) (.v 13)) (.v 8)
private noncomputable def fr56:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr57:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 9274189124 (.sub (.v 0) (.v 1))) (.mul 8877626426 (.v 1))) (.mul (-9208833394) (.v 2))) (.mul 3741669314 (.v 3))) (.mul 3925624404 (.sub (.v 4) (.v 5)))) (.mul (-3127236532) (.v 6))) (.mul (-797185610) (.sub (.v 7) (.v 5)))) (.mul 2299136591 (.v 8))) (.mul 312698181 (.v 9))) (.mul (-3557734147) (.v 16))) (.mul 1103587684 (.v 10))) (.mul 199693090 (.v 11))) (.mul 183930928 (.v 12))) (.k 0)
private noncomputable def fr58:FQ.R:=.le (.sub (.v 16) (.v 13)) (.v 8)
private noncomputable def fr59:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def fr60:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 13))
private noncomputable def fr61:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr62:FQ.R:=.le (.mul 3 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr63:FQ.R:=.le (.v 13) (.v 15)
private noncomputable def fr64:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr65:FQ.R:=.le (.sub (.v 16) (.v 13)) (.v 11)
private noncomputable def fr66:FQ.R:=.le (.v 16) (.v 13)
private noncomputable def fr67:FQ.R:=.le (.mul (-2) (.v 13)) (.v 12)
private noncomputable def fr68:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr69:FQ.R:=.le (.v 13) (.v 14)
private noncomputable def fr70:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr71:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr72:FQ.R:=.le (.sub (.v 15) (.v 13)) (.v 11)
private noncomputable def fr73:FQ.R:=.le (.v 15) (.v 13)
private noncomputable def fr74:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr75:FQ.R:=.le (.v 16) (.mul 2 (.v 13))
private noncomputable def fr76:FQ.R:=.le (.mul 2 (.v 13)) (.v 11)
private noncomputable def fr77:FQ.R:=.le (.mul 0 (.v 13)) (.v 12)
private noncomputable def fr78:FQ.R:=.le (.v 15) (.mul 2 (.v 13))
private noncomputable def fr79:FQ.R:=.le (.v 16) (.mul 3 (.v 13))
private noncomputable def fr80:FQ.R:=.le (.mul 7 (.v 13)) (.v 12)
private noncomputable def fr81:FQ.R:=.le (.v 15) (.mul 3 (.v 13))
private noncomputable def fr82:FQ.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def fr83:FQ.R:=.le (.mul 15 (.v 13)) (.v 12)
private noncomputable def fr84:FQ.R:=.eq (.v 14) (.v 13)
private noncomputable def fr85:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr86:FQ.R:=.le (.mul 2 (.v 13)) (.v 15)
private noncomputable def fr87:FQ.R:=.le (.add (.mul (-4) (.v 13)) (.mul 2 (.v 16))) (.v 12)
private noncomputable def fr88:FQ.R:=.le (.mul 2 (.v 13)) (.v 14)
private noncomputable def fr89:FQ.R:=.le (.add (.mul (-4) (.v 13)) (.mul 2 (.v 15))) (.v 12)
private noncomputable def fr90:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 14)) (.v 13))
private noncomputable def fr91:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def fr92:FQ.R:=.le (.mul 2 (.v 0)) (.v 1)
private noncomputable def fr93:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def fr94:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr95:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr96:FQ.R:=.eq (.v 14) (.mul 3 (.v 13))
private noncomputable def fr97:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr98:FQ.R:=.le (.mul 4 (.v 14)) (.v 15)
private noncomputable def fr99:FQ.R:=.le (.mul 4 (.v 13)) (.v 8)
private noncomputable def fr100:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def fr101:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr102:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fr103:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.v 13))
private noncomputable def fr104:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr105:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.v 13))
private noncomputable def fr106:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr107:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr108:FQ.R:=.le (.mul 3 (.v 13)) (.v 12)
private noncomputable def fr109:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr110:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 13))
private noncomputable def fr111:FQ.R:=.eq (.v 15) (.v 13)
private noncomputable def fr112:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 13))
private noncomputable def fr113:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr114:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def fr115:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 20))
private noncomputable def fr116:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fr117:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr118:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr119:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr120:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr121:FQ.R:=.le (.k 1) (.v 6)
private noncomputable def fr122:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr123:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def fr124:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def fr125:FQ.R:=.le (.v 7) (.k 89)
private noncomputable def fr126:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 7)
private noncomputable def fr127:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr128:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr129:FQ.R:=.le (.v 7) (.k 93)
private noncomputable def fr130:FQ.R:=.le (.add (.k 93) (.k 1)) (.v 7)
private noncomputable def fr131:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 23))
private noncomputable def fr132:FQ.R:=.le (.mul 2 (.add (.k 23) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr133:FQ.R:=.le (.v 7) (.k 97)
private noncomputable def fr134:FQ.R:=.le (.add (.k 97) (.k 1)) (.v 7)
private noncomputable def fr135:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 24))
private noncomputable def fr136:FQ.R:=.le (.mul 2 (.add (.k 24) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr137:FQ.R:=.le (.v 7) (.k 101)
private noncomputable def fr138:FQ.R:=.le (.add (.k 101) (.k 1)) (.v 7)
private noncomputable def fr139:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr140:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr141:FQ.R:=.le (.v 7) (.k 105)
private noncomputable def fr142:FQ.R:=.le (.add (.k 105) (.k 1)) (.v 7)
private noncomputable def fr143:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 26))
private noncomputable def fr144:FQ.R:=.le (.mul 2 (.add (.k 26) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr145:FQ.R:=.le (.v 7) (.k 109)
private noncomputable def fr146:FQ.R:=.le (.add (.k 109) (.k 1)) (.v 7)
private noncomputable def fr147:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 27))
private noncomputable def fr148:FQ.R:=.le (.mul 2 (.add (.k 27) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr149:FQ.R:=.le (.v 7) (.k 113)
private noncomputable def fr150:FQ.R:=.le (.add (.k 113) (.k 1)) (.v 7)
private noncomputable def fr151:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 28))
private noncomputable def fr152:FQ.R:=.le (.mul 2 (.add (.k 28) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr153:FQ.R:=.le (.v 7) (.k 117)
private noncomputable def fr154:FQ.R:=.le (.add (.k 117) (.k 1)) (.v 7)
private noncomputable def fr155:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 29))
private noncomputable def fr156:FQ.R:=.le (.mul 2 (.add (.k 29) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr157:FQ.R:=.le (.v 7) (.k 121)
private noncomputable def fr158:FQ.R:=.le (.add (.k 121) (.k 1)) (.v 7)
private noncomputable def fr159:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 30))
private noncomputable def fr160:FQ.R:=.le (.mul 2 (.add (.k 30) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr161:FQ.R:=.le (.v 7) (.k 125)
private noncomputable def fr162:FQ.R:=.le (.add (.k 125) (.k 1)) (.v 7)
private noncomputable def fr163:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 31))
private noncomputable def fr164:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr165:FQ.R:=.le (.v 7) (.k 129)
private noncomputable def fr166:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 7)
private noncomputable def fr167:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 32))
private noncomputable def fr168:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr169:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr170:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr171:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr172:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr173:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fr174:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.v 13))
private noncomputable def fr175:FQ.R:=.le (.mul 8 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr176:FQ.R:=.eq (.v 15) (.mul 2 (.v 13))
private noncomputable def fr177:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr178:FQ.R:=.eq (.v 15) (.mul 3 (.v 13))
private noncomputable def fr179:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr180:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 9545786838 (.sub (.v 0) (.v 1))) (.mul 8433733026 (.v 1))) (.mul (-23118312391) (.v 2))) (.mul 5308550556 (.v 3))) (.mul 6250610999 (.sub (.v 4) (.v 5)))) (.mul (-5343127533) (.v 6))) (.mul (-907481346) (.sub (.v 7) (.v 5)))) (.mul 164452346 (.sub (.add (.sub (.v 13) (.v 14)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 3818804589 (.v 8))) (.mul 48210493 (.v 15))) (.mul 960 (.v 9))) (.mul 1833028323 (.v 10))) (.mul 262059347 (.v 11))) (.mul 305504368 (.v 12))) (.k 0)
private noncomputable def fr181:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr182:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 9545786838 (.sub (.v 0) (.v 1))) (.mul 8433733026 (.v 1))) (.mul (-23118312391) (.v 2))) (.mul 5308550556 (.v 3))) (.mul 6250610999 (.sub (.v 4) (.v 5)))) (.mul (-5343127533) (.v 6))) (.mul (-907481346) (.sub (.v 7) (.v 5)))) (.mul 164452346 (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 3818804589 (.v 8))) (.mul 48210493 (.v 16))) (.mul 960 (.v 9))) (.mul 1833028323 (.v 10))) (.mul 262059347 (.v 11))) (.mul 305504368 (.v 12))) (.k 0)
private noncomputable def fr183:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr184:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr185:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 16)
private noncomputable def fr186:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 16)
private noncomputable def fr187:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 16) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def fr188:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr189:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr190:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 16))
private noncomputable def fr191:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr192:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 16))
private noncomputable def fr193:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 16))
private noncomputable def fr194:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr195:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 16))
private noncomputable def fr196:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr197:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 16) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr198:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 16))
private noncomputable def fr199:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr200:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr201:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr202:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 8))
private noncomputable def fr203:FQ.R:=.le (.mul 2 (.add (.k 8) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr204:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 9545786838 (.sub (.v 0) (.v 1))) (.mul 8433733026 (.v 1))) (.mul (-23118312391) (.v 2))) (.mul 5308550556 (.v 3))) (.mul 6250610999 (.sub (.v 4) (.v 5)))) (.mul (-5343127533) (.v 6))) (.mul (-907481346) (.sub (.v 7) (.v 5)))) (.mul 164452346 (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 3818804589 (.v 8))) (.mul 109963657 (.v 6))) (.mul 48210493 (.v 17))) (.mul 960 (.v 9))) (.mul (-5630800773) (.v 16))) (.mul 1833028323 (.v 10))) (.mul 262059347 (.v 11))) (.mul 305504368 (.v 12))) (.k 0)
private noncomputable def fr205:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 17)
private noncomputable def fr206:FQ.R:=.le (.add (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.k 66)) (.mul 3 (.add (.add (.v 17) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def fr207:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def fr208:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr209:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr210:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 9545786838 (.sub (.v 0) (.v 1))) (.mul 8433733026 (.v 1))) (.mul (-23118312391) (.v 2))) (.mul 5308550556 (.v 3))) (.mul 6250610999 (.sub (.v 4) (.v 5)))) (.mul (-5343127533) (.v 6))) (.mul (-907481346) (.sub (.v 7) (.v 5)))) (.mul 164452346 (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 3818804589 (.v 8))) (.mul 109963657 (.v 6))) (.mul 48210493 (.v 18))) (.mul 960 (.v 9))) (.mul (-5630800773) (.v 16))) (.mul 1833028323 (.v 10))) (.mul 262059347 (.v 11))) (.mul 305504368 (.v 12))) (.k 0)
private noncomputable def fr211:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr212:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 18)
private noncomputable def fr213:FQ.R:=.le (.v 13) (.v 16)
private noncomputable def fr214:FQ.R:=.le (.sub (.v 17) (.v 13)) (.v 11)
private noncomputable def fr215:FQ.R:=.le (.v 17) (.v 13)
private noncomputable def fr216:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr217:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr218:FQ.R:=.le (.v 17) (.mul 2 (.v 13))
private noncomputable def fr219:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 18) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def fr220:FQ.R:=.le (.v 17) (.mul 3 (.v 13))
private noncomputable def fr221:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr222:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr223:FQ.R:=.eq (.v 16) (.v 13)
private noncomputable def fr224:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr225:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr226:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr227:FQ.R:=.le (.mul 2 (.v 13)) (.v 16)
private noncomputable def fr228:FQ.R:=.le (.add (.mul (-4) (.v 13)) (.mul 2 (.v 17))) (.v 12)
private noncomputable def fr229:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 16)) (.v 13))
private noncomputable def fr230:FQ.R:=.le (.mul 4 (.v 16)) (.v 11)
private noncomputable def fr231:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr232:FQ.R:=.le (.mul 4 (.v 16)) (.v 17)
private noncomputable def fr233:FQ.R:=.eq (.v 16) (.mul 3 (.v 13))
private noncomputable def fr234:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr235:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 14)) (.v 4))
private noncomputable def fr236:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr237:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 13))
private noncomputable def fr238:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 13))
private noncomputable def fr239:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr240:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr241:FQ.R:=.le (.v 4) (.v 6)
private noncomputable def fr242:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 1))
private noncomputable def fr243:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.v 4))
private noncomputable def fr244:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr245:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr246:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 22))
private noncomputable def fr247:FQ.R:=.le (.v 7) (.k 84)
private noncomputable def fr248:FQ.R:=.le (.add (.k 84) (.k 1)) (.v 3)
private noncomputable def fr249:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 23))
private noncomputable def fr250:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr251:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr252:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 17)
private noncomputable def fr253:FQ.R:=.le (.sub (.v 9) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def fr254:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)))) (.mul 2 (.v 17))
private noncomputable def fr255:FQ.R:=.le (.v 3) (.k 56)
private noncomputable def fr256:FQ.R:=.le (.add (.k 56) (.k 1)) (.v 3)
private noncomputable def fr257:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr258:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 17))
private noncomputable def fr259:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 17)
private noncomputable def fr260:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr261:FQ.R:=.eq (.v 16) (.mul 2 (.v 13))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr28,fr29],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr91,fr92,fr93],[1,1,1]⟩,⟨[fr224,fr28,fr225],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr239,fr240,fr241,fr242,fr243,fr244,fr245,fr246],[7,10,12,(-6),1,(-6),2,10]⟩,⟨[fr240,fr241,fr242,fr243,fr244,fr245,fr248,fr249],[13,10,(-5),2,(-5),4,7,13]⟩]
private theorem frk2:FQ.allOk 7 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr0,fr15,fr1,fr30,fr2,fr31,fr6,fr7,fr23,fr10,fr11,fr32,fr25,fr33,fr34],[1,45989299,1210332708,3127236532,396562698,3128438794,2299136591,1103587684,199693090,220728036,3525001492,981406101,183930928,312698181,7181126530]⟩,⟨[fr0,fr15,fr1,fr16,fr35,fr31,fr6,fr7,fr23,fr36,fr10,fr11,fr32,fr25,fr37],[2,1096964537,8675138480,793125396,625396362,5006084864,4598273182,2207175368,399386180,10274416820,4071624984,10276821344,2967798141,367861856,4019943756]⟩,⟨[fr0,fr1,fr16,fr35,fr31,fr6,fr7,fr23,fr36,fr10,fr11,fr32,fr25,fr38,fr39],[2,8675138480,793125396,1722360899,2812155790,4598273182,2207175368,399386180,5886558672,6265554058,5888963196,1870833604,367861856,1096964537,367914392]⟩,⟨[fr0,fr15,fr1,fr30,fr2,fr3,fr4,fr6,fr23,fr8,fr10,fr11,fr32,fr18,fr19],[4,460546185,6689828716,1843688836,1586250792,1250792724,8816759408,9196546364,798772360,1848497884,13396667320,3434748676,1259310081,4414350736,735723712]⟩,⟨[fr0,fr15,fr1,fr30,fr2,fr3,fr26,fr31,fr6,fr7,fr23,fr10,fr11,fr42,fr43],[3,1978600632,3630998124,9381709596,1189688094,938094543,7181126530,2204189852,6897409773,3310763052,599079270,7843310638,10575004476,2944218303,551792784]⟩]
private theorem frk3:FQ.allOk 14 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,1672457179,396562698,312698181,2204189852,399193936,2299136591,1103587684,462124471,460922209,2888244621,60299297,199693090,183930928,399193936]⟩,⟨[fr0,fr15,fr1,fr30,fr2,fr35,fr26,fr31,fr6,fr7,fr23,fr10,fr32,fr25,fr40,fr41],[3,2781719016,14206002600,9381709596,1189688094,938094543,5930333806,1578793490,6897409773,3310763052,599079270,8468707000,5587969422,551792784,21150008952,10575004476]⟩,⟨[fr44,fr15,fr1,fr45,fr46,fr30,fr2,fr3,fr47,fr26,fr6,fr7,fr23,fr48,fr43,fr49],[2,1686957345,5912934253,801245824,4294596188,1960958403,1594371220,625396362,5783304320,12040181908,4598273182,2207175368,399386180,4293514661,367861856,3557734147]⟩,⟨[fr44,fr15,fr1,fr45,fr2,fr3,fr47,fr26,fr6,fr55,fr7,fr23,fr48,fr56,fr19,fr49],[6,7767189202,19327081780,6698333660,9077709848,1876189086,171528208,18942160972,10618261504,3176558042,6621526104,1198158540,18763419192,1073649047,1103585568,9084923420]⟩,⟨[fr44,fr15,fr1,fr45,fr2,fr3,fr31,fr4,fr55,fr7,fr70,fr71,fr82,fr83,fr84,fr34],[3,6399,4824293004,3347964568,4537652662,938094543,3606786,9381709596,6897409773,3310763052,(-2146095832),4541259448,599079270,551792784,3775792668,393370638]⟩,⟨[fr44,fr15,fr1,fr45,fr30,fr2,fr35,fr4,fr55,fr7,fr70,fr71,fr82,fr83,fr84,fr85],[3,6399,6696875304,3349166830,1872582300,4538854924,938094543,7509127296,6897409773,3310763052,(-2147298094),4735540243,599079270,551792784,3775792668,1679503767]⟩,⟨[fr44,fr15,fr1,fr45,fr2,fr26,fr4,fr55,fr7,fr70,fr71,fr82,fr83,fr84,fr33,fr34],[3,6399,4824293004,3349166830,4538854924,3606786,9381709596,6897409773,3310763052,(-2147298094),4542461710,599079270,551792784,3775792668,938094543,382550280]⟩,⟨[fr44,fr15,fr1,fr16,fr30,fr35,fr55,fr7,fr107,fr170,fr84,fr19,fr112,fr12,fr171,fr172],[2,21813672,8677543004,793125396,5314195644,625396362,4598273182,2207175368,6727016298,470138710,4397749952,367861856,(-1870834657),399386180,(-8490398404),5006084864]⟩]
private theorem frk4:FQ.allOk 15 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr15,fr1,fr16,fr2,fr3,fr4,fr17,fr6,fr8,fr9,fr10,fr12,fr18,fr19,fr20],[2,4232,3284615061,60299297,732826099,625396362,4528978298,798387872,4598273182,863949645,861545121,6017686430,399386180,2207175368,367861856,798387872]⟩,⟨[fr0,fr15,fr1,fr16,fr21,fr3,fr22,fr17,fr6,fr7,fr23,fr8,fr9,fr24,fr25,fr20],[2,1053,2551788962,793125396,2954360330,625396362,2997315248,1564219397,4598273182,2207175368,399386180,131123546,9077709848,(-1870834657),367861856,1564219397]⟩,⟨[fr0,fr15,fr1,fr2,fr3,fr26,fr22,fr17,fr6,fr23,fr9,fr10,fr24,fr18,fr19,fr20],[1,481962431,1210332708,396562698,312698181,924248942,1102094926,1211453283,2299136591,199693090,3127236532,221930298,(-681653405),1103587684,183930928,1211453283]⟩,⟨[fr0,fr15,fr1,fr2,fr3,fr26,fr22,fr17,fr6,fr7,fr23,fr9,fr10,fr27,fr19,fr20],[1,60028152,1210332708,396562698,312698181,924248942,1102094926,1211453283,2299136591,1103587684,199693090,3127236532,221930298,681653405,183930928,1211453283]⟩,⟨[fr50,fr15,fr1,fr45,fr51,fr30,fr2,fr3,fr26,fr52,fr6,fr53,fr7,fr23,fr48,fr43,fr54],[1,138260646,3661685153,1474271959,372177033,275261175,1870834657,312698181,1024022752,701472014,888700538,1410436053,1103587684,199693090,2851975357,183930928,1073649047]⟩,⟨[fr50,fr15,fr1,fr45,fr51,fr2,fr3,fr26,fr52,fr6,fr53,fr7,fr23,fr48,fr56,fr19,fr54],[2,166416822,7653683716,2838439448,634249596,3631564844,625396362,2708672324,1182735088,1116774256,3481498926,2207175368,399386180,6254473064,55052235,367861856,1816984684]⟩,⟨[fr44,fr15,fr1,fr45,fr30,fr2,fr3,fr26,fr6,fr7,fr69,fr70,fr71,fr72,fr73,fr67,fr74],[3,9045145872,324713346,3349166830,9381709596,4538854924,938094543,9385316382,6897409773,3310763052,17089376067,(-2147298094),42882052,599079270,6341565357,551792784,6940644627]⟩,⟨[fr44,fr15,fr1,fr45,fr30,fr2,fr3,fr26,fr6,fr7,fr69,fr70,fr71,fr78,fr76,fr77,fr74],[3,4406245353,324713346,3349166830,9381709596,4538854924,938094543,9385316382,6897409773,3310763052,17089376067,(-2147298094),42882052,6940644627,599079270,551792784,6940644627]⟩,⟨[fr44,fr15,fr1,fr45,fr30,fr2,fr3,fr26,fr6,fr7,fr69,fr70,fr71,fr72,fr81,fr80,fr74],[3,1328150214,324713346,3349166830,9381709596,4538854924,938094543,9385316382,6897409773,3310763052,17089376067,(-2147298094),42882052,599079270,6341565357,551792784,6940644627]⟩,⟨[fr44,fr15,fr1,fr45,fr30,fr2,fr3,fr26,fr55,fr7,fr70,fr71,fr72,fr88,fr89,fr74,fr90],[3,1604052978,324713346,3349166830,9381709596,4538854924,938094543,9385316382,6897409773,3310763052,(-2147298094),42882052,599079270,3034866684,551792784,6940644627,5237979789]⟩,⟨[fr44,fr15,fr1,fr45,fr30,fr2,fr3,fr26,fr4,fr7,fr70,fr71,fr88,fr89,fr74,fr94,fr95],[3,3862562232,4216086052,3349166830,1598964184,4538854924,938094543,1602570970,7782745412,3310763052,(-2147298094),3934254758,3034866684,551792784,1103585568,599079270,(-6897409773)]⟩,⟨[fr44,fr15,fr1,fr45,fr2,fr3,fr31,fr4,fr7,fr70,fr71,fr89,fr74,fr94,fr96,fr97,fr34],[3,19143,2617121868,3347964568,4537652662,938094543,3606786,9381709596,3310763052,(-2146095832),2334088312,551792784,1103585568,599079270,(-735730093),2299136591,4807712910]⟩,⟨[fr44,fr15,fr1,fr45,fr30,fr2,fr35,fr4,fr7,fr70,fr71,fr89,fr94,fr98,fr96,fr97,fr85],[3,19143,6696875304,3349166830,1872582300,4538854924,938094543,7509127296,3310763052,(-2147298094),4735540243,551792784,599079270,1103585568,(-735730093),2299136591,1679503767]⟩,⟨[fr44,fr15,fr1,fr45,fr2,fr26,fr4,fr7,fr70,fr71,fr89,fr74,fr94,fr96,fr97,fr33,fr34],[3,19143,2617121868,3349166830,4538854924,3606786,9381709596,3310763052,(-2147298094),2335290574,551792784,1103585568,599079270,(-735730093),2299136591,938094543,4796892552]⟩,⟨[fr44,fr15,fr1,fr45,fr30,fr2,fr3,fr26,fr4,fr55,fr7,fr70,fr71,fr89,fr74,fr94,fr99],[3,6069752511,4216086052,3349166830,1598964184,4538854924,938094543,1602570970,7782745412,3862543089,3310763052,(-2147298094),3934254758,551792784,1103585568,599079270,3034866684]⟩,⟨[fr50,fr15,fr45,fr30,fr35,fr26,fr52,fr31,fr6,fr7,fr63,fr100,fr101,fr102,fr19,fr103,fr12],[3,1580126719,11494771118,2957749928,938094543,736038370,1521543388,2208458762,6897409773,3310763052,4890883423,(-7618582808),81730062,6342229606,551792784,916977508,599079270]⟩,⟨[fr50,fr15,fr1,fr45,fr30,fr104,fr35,fr26,fr52,fr6,fr7,fr23,fr63,fr100,fr102,fr19,fr105],[60,12361937029,3763077028,216971590036,67251515962,11859594430,18761890860,31407676752,39591623056,137948195460,66215261040,11981585400,106484549208,(-159974299014),120382675958,11035855680,15925892699]⟩,⟨[fr50,fr15,fr45,fr30,fr104,fr106,fr35,fr26,fr52,fr6,fr7,fr63,fr100,fr102,fr19,fr60,fr12],[14,2277703356,52006499252,15002122936,2453648948,3763077028,4377774534,5070611692,8736301776,32187912274,15450227576,25222702518,(-37515490288),28779188512,2575032992,3747400605,2795703260]⟩,⟨[fr50,fr15,fr1,fr45,fr30,fr3,fr35,fr26,fr52,fr6,fr7,fr23,fr63,fr100,fr101,fr102,fr77],[6,1747126570,2189176905,20070639696,4686435893,1440169413,436019673,6580156185,3772812411,13794819546,6621526104,1198158540,2945285110,(-6441894282),2851975357,11225007942,1103585568]⟩,⟨[fr50,fr15,fr45,fr3,fr26,fr31,fr22,fr4,fr6,fr53,fr7,fr100,fr107,fr101,fr102,fr108,fr12],[20,1404510172,62252059274,6253963620,31995047424,4650073046,1400284644,23123086122,36351386312,9631345508,22071753680,(-22101692914),2953748497,4329987901,35091656617,3678618560,3993861800]⟩,⟨[fr50,fr15,fr1,fr45,fr109,fr30,fr2,fr35,fr52,fr6,fr7,fr23,fr63,fr100,fr102,fr67,fr110],[30,551752527,394648,119854614428,41712989908,35302492444,14722288336,9380945430,25030424320,68974097730,33107630520,5990792700,60358031262,(-83545027836),58514603516,5517927840,8555926071]⟩,⟨[fr50,fr15,fr1,fr16,fr51,fr30,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr33,fr34],[6,65441016,16647312630,2379376188,3128438794,6557270550,6256877588,13794819546,6621526104,27233129544,12206148642,13193249856,1103585568,(-5612503971),1198158540,1876189086,48996122776]⟩,⟨[fr50,fr15,fr16,fr51,fr35,fr52,fr53,fr7,fr107,fr113,fr101,fr111,fr19,fr112,fr12,fr114,fr115],[222,542632520484,88036918956,777982133476,69418996182,185225139968,510408323202,244996465848,288011256169,2504737627,85372141540,(-52060958220),40832666016,(-207662646927),44331865980,707090848824,810316804338]⟩,⟨[fr50,fr15,fr1,fr16,fr3,fr52,fr53,fr7,fr100,fr107,fr101,fr111,fr19,fr112,fr12,fr114,fr116],[30,61477040820,25498954232,11896880940,9380945430,31284387940,68974097730,33107630520,130323837820,55253000364,45879871112,114886117872,5517927840,(-46407470577),5990792700,23968612424,73379802888]⟩,⟨[fr50,fr1,fr16,fr51,fr3,fr52,fr53,fr7,fr107,fr101,fr111,fr19,fr112,fr12,fr114,fr117,fr118],[510,1454504897832,202246975980,703207482360,159476072310,531834594980,1172559661410,562829718840,775542644624,57514073292,411828460392,93804773280,(-357869460247),101843475900,1062499857464,476773509152,587623156900]⟩,⟨[fr50,fr1,fr16,fr51,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr114,fr34,fr119],[6,14537903632,2379376188,5237847792,1876189086,6256877588,13794819546,6621526104,22916150024,10031298628,13258690872,1103585568,(-5612503971),1198158540,4316979520,44679143256,98161524]⟩,⟨[fr50,fr15,fr1,fr16,fr35,fr52,fr53,fr7,fr107,fr113,fr111,fr19,fr112,fr12,fr114,fr120,fr121],[18,196323048,47620606960,7138128564,5628567258,15018254592,41384458638,19864578312,30065866606,4231248390,39579749568,3310756704,(-16837511913),3594475620,30477280076,(-15459025484),13126799356]⟩,⟨[fr50,fr15,fr16,fr51,fr30,fr3,fr52,fr53,fr7,fr107,fr113,fr101,fr111,fr19,fr112,fr12,fr115],[6,28429998472,2379376188,19775751424,46639072832,1876189086,6256877588,13794819546,6621526104,12249030694,2996819770,8677543004,(-15171307600),1103585568,(-5612503971),1198158540,42546836184]⟩,⟨[fr50,fr15,fr1,fr16,fr51,fr3,fr52,fr6,fr7,fr107,fr101,fr19,fr112,fr12,fr34,fr122,fr123],[24,108214041672,147909145551,9517504752,39011704294,7504756344,25027510352,55179278184,26486104416,1114674027,21346404882,4414342272,(-22450015884),4792634160,191525794996,53707271886,107817844149]⟩,⟨[fr50,fr16,fr51,fr30,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr124,fr118],[6,2379376188,8644822496,23171862672,1876189086,6256877588,13794819546,6621526104,38364058472,17755252852,13258690872,1103585568,(-5612503971),1198158540,48996122776,11130928928,22163696332]⟩,⟨[fr50,fr1,fr16,fr51,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr119,fr125],[6,23171862672,2379376188,920868272,1876189086,6256877588,13794819546,6621526104,22916150024,10031298628,13258690872,1103585568,(-5612503971),1198158540,48996122776,8732120564,4316979520]⟩,⟨[fr50,fr16,fr51,fr30,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr126,fr127],[6,2379376188,8644822496,23171862672,1876189086,6256877588,13794819546,6621526104,38364058472,17755252852,13258690872,1103585568,(-5612503971),1198158540,48996122776,11130928928,22163696332]⟩]
private theorem frk5:FQ.allOk 16 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr50,fr1,fr16,fr51,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr128,fr129],[6,23171862672,2379376188,920868272,1876189086,6256877588,13794819546,6621526104,22916150024,10031298628,13258690872,1103585568,(-5612503971),1198158540,48996122776,8732120564,4316979520]⟩,⟨[fr50,fr16,fr51,fr30,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr130,fr131],[6,2379376188,8644822496,23171862672,1876189086,6256877588,13794819546,6621526104,38364058472,17755252852,13258690872,1103585568,(-5612503971),1198158540,48996122776,11130928928,22163696332]⟩,⟨[fr50,fr1,fr16,fr51,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr132,fr133],[6,23171862672,2379376188,920868272,1876189086,6256877588,13794819546,6621526104,22916150024,10031298628,13258690872,1103585568,(-5612503971),1198158540,48996122776,8732120564,4316979520]⟩,⟨[fr50,fr16,fr51,fr30,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr134,fr135],[6,2379376188,8644822496,23171862672,1876189086,6256877588,13794819546,6621526104,38364058472,17755252852,13258690872,1103585568,(-5612503971),1198158540,48996122776,11130928928,22163696332]⟩,⟨[fr50,fr1,fr16,fr3,fr52,fr53,fr7,fr100,fr107,fr101,fr111,fr19,fr112,fr12,fr34,fr136,fr137],[6,24553165080,2379376188,1876189086,6256877588,13794819546,6621526104,21074413480,1381302408,9110430356,13258690872,1103585568,(-5612503971),1198158540,43470913144,9652988836,4777413656]⟩,⟨[fr50,fr16,fr51,fr30,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr138,fr139],[6,2379376188,8644822496,23171862672,1876189086,6256877588,13794819546,6621526104,38364058472,17755252852,13258690872,1103585568,(-5612503971),1198158540,48996122776,11130928928,22163696332]⟩,⟨[fr50,fr1,fr16,fr3,fr52,fr53,fr7,fr100,fr107,fr101,fr111,fr19,fr112,fr12,fr34,fr140,fr141],[6,24553165080,2379376188,1876189086,6256877588,13794819546,6621526104,21074413480,1381302408,9110430356,13258690872,1103585568,(-5612503971),1198158540,43470913144,9652988836,4777413656]⟩,⟨[fr50,fr16,fr51,fr30,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr142,fr143],[6,2379376188,8644822496,23171862672,1876189086,6256877588,13794819546,6621526104,38364058472,17755252852,13258690872,1103585568,(-5612503971),1198158540,48996122776,11130928928,22163696332]⟩,⟨[fr50,fr1,fr16,fr3,fr52,fr53,fr7,fr100,fr107,fr101,fr111,fr19,fr112,fr12,fr34,fr144,fr145],[6,24553165080,2379376188,1876189086,6256877588,13794819546,6621526104,21074413480,1381302408,9110430356,13258690872,1103585568,(-5612503971),1198158540,43470913144,9652988836,4777413656]⟩,⟨[fr50,fr16,fr51,fr30,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr146,fr147],[6,2379376188,8644822496,23171862672,1876189086,6256877588,13794819546,6621526104,38364058472,17755252852,13258690872,1103585568,(-5612503971),1198158540,48996122776,11130928928,22163696332]⟩,⟨[fr50,fr1,fr16,fr35,fr52,fr53,fr7,fr100,fr107,fr101,fr111,fr19,fr112,fr12,fr34,fr148,fr149],[6,26429354166,2379376188,1876189086,5006084864,13794819546,6621526104,18572828032,3257491494,7859637632,13258690872,1103585568,(-5612503971),1198158540,37216949524,10903781560,5402810018]⟩,⟨[fr50,fr16,fr51,fr30,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr150,fr151],[6,2379376188,8644822496,23171862672,1876189086,6256877588,13794819546,6621526104,38364058472,17755252852,13258690872,1103585568,(-5612503971),1198158540,48996122776,11130928928,22163696332]⟩,⟨[fr50,fr1,fr16,fr35,fr52,fr53,fr7,fr100,fr107,fr101,fr111,fr19,fr112,fr12,fr34,fr152,fr153],[6,26429354166,2379376188,1876189086,5006084864,13794819546,6621526104,18572828032,3257491494,7859637632,13258690872,1103585568,(-5612503971),1198158540,37216949524,10903781560,5402810018]⟩,⟨[fr50,fr16,fr51,fr30,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr154,fr155],[6,2379376188,8644822496,23171862672,1876189086,6256877588,13794819546,6621526104,38364058472,17755252852,13258690872,1103585568,(-5612503971),1198158540,48996122776,11130928928,22163696332]⟩,⟨[fr50,fr1,fr16,fr35,fr52,fr53,fr7,fr100,fr107,fr101,fr111,fr19,fr112,fr12,fr34,fr156,fr157],[6,26429354166,2379376188,1876189086,5006084864,13794819546,6621526104,18572828032,3257491494,7859637632,13258690872,1103585568,(-5612503971),1198158540,37216949524,10903781560,5402810018]⟩,⟨[fr50,fr16,fr51,fr30,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr158,fr159],[6,2379376188,8644822496,23171862672,1876189086,6256877588,13794819546,6621526104,38364058472,17755252852,13258690872,1103585568,(-5612503971),1198158540,48996122776,11130928928,22163696332]⟩,⟨[fr50,fr1,fr16,fr35,fr52,fr53,fr7,fr100,fr107,fr101,fr111,fr19,fr112,fr12,fr34,fr160,fr161],[6,26429354166,2379376188,1876189086,5006084864,13794819546,6621526104,18572828032,3257491494,7859637632,13258690872,1103585568,(-5612503971),1198158540,37216949524,10903781560,5402810018]⟩,⟨[fr50,fr16,fr51,fr30,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr162,fr163],[6,2379376188,8644822496,23171862672,1876189086,6256877588,13794819546,6621526104,38364058472,17755252852,13258690872,1103585568,(-5612503971),1198158540,48996122776,11130928928,22163696332]⟩,⟨[fr50,fr1,fr16,fr35,fr52,fr53,fr7,fr100,fr107,fr101,fr111,fr19,fr112,fr12,fr34,fr164,fr165],[6,26429354166,2379376188,1876189086,5006084864,13794819546,6621526104,18572828032,3257491494,7859637632,13258690872,1103585568,(-5612503971),1198158540,37216949524,10903781560,5402810018]⟩,⟨[fr50,fr16,fr51,fr30,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr166,fr167],[6,2379376188,8644822496,23171862672,1876189086,6256877588,13794819546,6621526104,38364058472,17755252852,13258690872,1103585568,(-5612503971),1198158540,48996122776,11130928928,22163696332]⟩,⟨[fr50,fr1,fr16,fr51,fr30,fr3,fr52,fr53,fr7,fr100,fr101,fr111,fr19,fr112,fr12,fr34,fr168],[6,16696393392,2379376188,3079358032,6475469280,1876189086,6256877588,13794819546,6621526104,27233129544,12189788388,13258690872,1103585568,(-5612503971),1198158540,48996122776,98161524]⟩,⟨[fr50,fr15,fr16,fr30,fr3,fr26,fr52,fr53,fr7,fr107,fr113,fr101,fr111,fr19,fr112,fr12,fr169],[26,283577736,10310630148,46963629384,8130152706,14976666680,22120913988,59777551366,28693279784,50583021894,13485441226,7373637996,57170749376,4782204128,(-24320850541),5192020340,90687145064]⟩,⟨[fr50,fr15,fr1,fr16,fr35,fr52,fr53,fr7,fr107,fr113,fr101,fr111,fr19,fr112,fr12,fr38,fr173],[26,283577736,43723515680,10310630148,34348085368,4214412636,59777551366,28693279784,58803813902,18328295898,12216492668,57170749376,4782204128,(-24320850541),5192020340,26217932662,32435065368]⟩,⟨[fr50,fr15,fr1,fr45,fr30,fr3,fr26,fr52,fr53,fr7,fr23,fr107,fr113,fr101,fr102,fr19,fr174],[26,1546548757,61418025644,32567431884,35969254504,8130152706,24871604072,18822601524,59777551366,28693279784,5192020340,27494834646,5239660066,13420544180,21439031016,4782204128,(-13601335033)]⟩,⟨[fr50,fr15,fr1,fr45,fr30,fr3,fr26,fr52,fr53,fr7,fr23,fr107,fr113,fr101,fr102,fr19,fr175],[26,15147883790,61418025644,32567431884,35969254504,8130152706,24871604072,18822601524,59777551366,28693279784,5192020340,27494834646,5239660066,13420544180,21439031016,4782204128,13601335033]⟩,⟨[fr50,fr15,fr1,fr45,fr2,fr3,fr26,fr31,fr4,fr7,fr23,fr100,fr107,fr102,fr176,fr177,fr25],[7,11690015234,2292109018,17939152148,2785941718,2188887267,6282338046,2690652446,12926081066,7725113788,1397851630,(-8964574658),2794357552,8964574658,(-9118966424),(-16093956137),1287516496]⟩,⟨[fr50,fr15,fr1,fr45,fr2,fr3,fr26,fr31,fr4,fr7,fr23,fr100,fr107,fr102,fr178,fr179,fr25],[21,14145076563,6876327054,53817456444,8357825154,6566661801,18847014138,8071957338,38778243198,23175341364,4193554890,(-26893723974),8383072656,26893723974,(-11262943135),16093956137,3862549488]⟩,⟨[fr50,fr15,fr1,fr45,fr2,fr3,fr26,fr31,fr4,fr53,fr7,fr23,fr100,fr107,fr102,fr99,fr25],[7,22952958369,2292109018,17939152148,2785941718,2188887267,6282338046,2690652446,12926081066,6974989713,7725113788,1397851630,(-8964574658),2794357552,8964574658,9118966424,1287516496]⟩,⟨[fr180,fr1,fr16,fr21,fr181,fr3,fr47,fr5,fr6,fr7,fr8,fr9,fr10,fr12,fr13,fr14],[4,8870783058,4448215248,3629912426,192841972,1315622608,20056856968,657820103,15275218356,7332113292,21372497174,3629925384,21234202224,1048237388,1222017472,10719]⟩]
private theorem frk6:FQ.allOk 16 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr57,fr15,fr1,fr45,fr2,fr3,fr47,fr26,fr17,fr58,fr7,fr59,fr48,fr60,fr12,fr19,fr20],[6,494384332,26878667116,6698333660,9077709848,1876189086,171528208,18942160972,766669042,13794819546,6621526104,7551585336,18763419192,(-1073649047),1198158540,1103585568,766669042]⟩,⟨[fr57,fr15,fr1,fr45,fr61,fr2,fr3,fr26,fr17,fr58,fr7,fr23,fr59,fr48,fr62,fr19,fr20],[6,369874839,27050195324,6698333660,171528208,9077709848,1876189086,18770632764,766669042,13794819546,6621526104,1198158540,7551585336,18763419192,1073649047,1103585568,766669042]⟩,⟨[fr50,fr15,fr1,fr45,fr51,fr30,fr2,fr3,fr52,fr31,fr6,fr7,fr63,fr64,fr65,fr66,fr67,fr68],[58,38187675603,122722387156,61524296858,107432830936,181379718856,84524933342,18136494498,44494165508,47966953528,133349922278,64008085672,97505412362,37879609494,11582199220,26399549891,10667993824,37981749111]⟩,⟨[fr50,fr15,fr1,fr45,fr51,fr30,fr2,fr3,fr52,fr31,fr6,fr7,fr63,fr64,fr75,fr76,fr77,fr68],[58,44706312580,122722387156,61524296858,107432830936,181379718856,84524933342,18136494498,44494165508,47966953528,133349922278,64008085672,97505412362,37879609494,37981749111,11582199220,10667993824,37981749111]⟩,⟨[fr50,fr15,fr1,fr45,fr51,fr30,fr2,fr3,fr26,fr4,fr6,fr53,fr7,fr64,fr65,fr79,fr80,fr68],[2,149985783,2263433516,2948543918,3113318980,2160557160,3741669314,625396362,2162961684,4093915904,3709442848,888830334,2207175368,322006962,399386180,378943565,367861856,778329745]⟩,⟨[fr50,fr15,fr1,fr45,fr51,fr30,fr2,fr3,fr26,fr4,fr53,fr7,fr64,fr12,fr65,fr86,fr87,fr68],[2,1306559057,2263433516,2948543918,3113318980,2160557160,3741669314,625396362,2162961684,4093915904,4598273182,2207175368,322006962,356780147,42606033,3709442848,367861856,778329745]⟩,⟨[fr182,fr15,fr1,fr16,fr183,fr3,fr47,fr17,fr6,fr8,fr9,fr10,fr184,fr12,fr18,fr19,fr20],[4,8460,8870783058,4448215248,192841972,1315622608,20056856968,657820103,15275218356,21372497174,12958,24864114650,3629912426,1048237388,7332113292,1222017472,10719]⟩,⟨[fr182,fr15,fr16,fr61,fr51,fr21,fr26,fr17,fr6,fr185,fr7,fr23,fr8,fr9,fr24,fr25,fr20,fr186],[18,1541917724,20016968616,41143037308,2183411482,93383975860,232865786,22037812165,68738482602,538883222,32994509814,4717068246,49287347952,138089512020,(-28255300466),5499078624,19077669937,328905652]⟩,⟨[fr182,fr15,fr16,fr61,fr21,fr47,fr17,fr6,fr187,fr7,fr23,fr8,fr9,fr188,fr24,fr25,fr38,fr189],[6,950620975,6672322872,7424305246,33584019352,17357779614,986714076,22912827534,96420986,10998169938,1572356082,26273518758,39369265792,3712184780,(-9855081889),1833026208,340669752,3712184780]⟩,⟨[fr182,fr15,fr16,fr21,fr3,fr47,fr17,fr6,fr187,fr7,fr23,fr8,fr9,fr188,fr24,fr25,fr20,fr190],[368,26132377850,409235802816,2398863608845,97894986992,975514489564,97641136491,1405320088752,964262206,674554422864,96437839696,1537197137498,2790815716476,74243374030,(-572272647242),112425607424,37122673163,7424337403]⟩,⟨[fr182,fr15,fr16,fr21,fr3,fr47,fr17,fr191,fr6,fr187,fr7,fr23,fr8,fr9,fr188,fr24,fr25,fr192],[1216,54070630910,1352257435392,7632934066845,168535879312,5418456559872,51490884822,148483167914,4643666380224,9642224730,2228962440768,318664165952,6215678510076,7840255423652,296976111556,(-1858708042814),371493311488,14848642649]⟩,⟨[fr182,fr15,fr1,fr16,fr61,fr51,fr21,fr3,fr17,fr6,fr7,fr23,fr8,fr9,fr24,fr25,fr20,fr193],[4,336453140,5207431530,4448215248,8486338648,2892629580,21103050256,1315622608,1815194905,15275218356,7332113292,1048237388,11344068690,30649386768,(-6272760416),1222017472,1157385521,96420986]⟩,⟨[fr182,fr15,fr16,fr61,fr194,fr21,fr3,fr191,fr6,fr7,fr23,fr8,fr9,fr188,fr24,fr25,fr195,fr196],[66,23140420828,73395551592,310784364036,137769263987,271614913061,21707773032,10853854836,252041102874,120979869318,17295916902,187177133385,420334993500,107627374675,(-121089490882),20163288288,1590946269,8794472009]⟩,⟨[fr182,fr15,fr16,fr61,fr194,fr51,fr21,fr183,fr17,fr6,fr7,fr23,fr8,fr9,fr24,fr25,fr38,fr186],[170,45639493060,189049148040,56905730880,317730391195,36159576830,1064431584015,963868444,27956898820,649196780130,311614814910,44550088990,445963342495,1490640345300,(-297932552290),51935742560,74260515748,7231915366]⟩,⟨[fr182,fr15,fr1,fr16,fr21,fr3,fr47,fr191,fr6,fr7,fr23,fr8,fr9,fr188,fr24,fr25,fr195,fr197],[200,6159259210,81555057290,222410762400,1261979280105,65781130400,941564897000,32890469200,763760917800,366605664600,52411869400,1037985883000,1273845356100,64881734470,(-302974623010),61100873600,1622029963,2132679558]⟩,⟨[fr182,fr15,fr1,fr16,fr61,fr21,fr3,fr47,fr191,fr6,fr7,fr23,fr8,fr9,fr188,fr24,fr25,fr198],[2,168226570,5762770398,2224107624,4469618954,10438300313,657811304,9415648970,328904692,7637609178,3666056646,524118694,10379858830,10503644084,3045829818,(-3136380208),611008736,48210493]⟩,⟨[fr182,fr15,fr16,fr61,fr51,fr26,fr17,fr6,fr185,fr187,fr23,fr8,fr9,fr10,fr24,fr18,fr19,fr20],[24,3518016149,26689291488,72837558720,170334876,20483367704,27958491728,91651310136,170334876,328905652,6289424328,59796162200,68268563716,102694559564,(-9807389717),43992679752,7332104832,24011635424]⟩,⟨[fr182,fr15,fr16,fr61,fr51,fr21,fr26,fr17,fr6,fr185,fr187,fr7,fr23,fr8,fr9,fr27,fr19,fr20],[6,5170001474,6672322872,18209389680,42583719,25673639891,5120841926,6989622932,22912827534,42583719,82226413,10998169938,1572356082,14949040550,42740780820,8870257402,1833026208,6002908856]⟩,⟨[fr182,fr15,fr1,fr16,fr2,fr183,fr31,fr17,fr6,fr7,fr23,fr36,fr11,fr32,fr25,fr33,fr34],[4,314303723,8870796016,3722885172,725330076,192841972,22688137380,657809384,15275218356,7332113292,1048237388,21372510132,22097848688,6250610999,1222017472,1315622608,68199419128]⟩,⟨[fr182,fr15,fr1,fr16,fr183,fr35,fr52,fr191,fr6,fr7,fr23,fr36,fr10,fr11,fr32,fr25,fr38,fr37],[4,5492972431,8870796016,4448215248,192841972,10357354614,657809384,657809384,15275218356,7332113292,1048237388,42087184964,24864127608,42087193444,11429279707,1222017472,9041732006,20714674832]⟩,⟨[fr182,fr1,fr16,fr183,fr35,fr31,fr17,fr6,fr7,fr23,fr36,fr10,fr32,fr25,fr38,fr39,fr199],[4,8870796016,4448215248,192841972,6943841607,8800454166,657809384,15275218356,7332113292,1048237388,20115295240,36178977162,5936307276,1222017472,5628218999,1257214892,20115303720]⟩,⟨[fr182,fr15,fr1,fr16,fr183,fr35,fr52,fr191,fr6,fr7,fr23,fr36,fr32,fr25,fr38,fr200,fr201,fr202],[8,6680178403,134421168300,8896430496,385683944,20714709228,1315618768,1315618768,30550436712,14664226584,2096474776,66951304092,18552792955,2444034944,18083464012,49728255216,116679576268,24206283828]⟩,⟨[fr182,fr1,fr16,fr183,fr35,fr26,fr52,fr191,fr6,fr7,fr23,fr36,fr10,fr32,fr25,fr38,fr201,fr203],[1,7246524934,1112053812,48210493,2357265403,464146501,164452346,164452346,3818804589,1833028323,262059347,5028823810,6216031902,1484076819,305504368,2028359751,5028825930,314303723]⟩,⟨[fr182,fr15,fr16,fr30,fr3,fr26,fr191,fr6,fr185,fr7,fr23,fr36,fr10,fr11,fr32,fr25,fr40,fr41],[2,625058115,2224107624,2024857904,657811304,11344068690,328904692,7637609178,96420986,3666056646,524118694,8564976176,13163789958,9279601704,3593211753,611008736,3317924350,1871625014]⟩,⟨[fr182,fr15,fr16,fr30,fr3,fr26,fr191,fr6,fr185,fr7,fr23,fr36,fr10,fr11,fr32,fr25,fr40,fr195],[12,3616661189,13344645744,10277522410,3946867824,68064412140,1973428152,45825655068,43775912,21996339876,3144712164,52459357064,78447989744,62629360276,21425583017,3666052416,19372796096,267375002]⟩,⟨[fr182,fr15,fr16,fr30,fr2,fr3,fr26,fr191,fr6,fr7,fr23,fr36,fr10,fr11,fr32,fr25,fr40,fr198],[4,1278513583,3155116150,2716990430,1293099098,1315622608,22688137380,657809384,15275218356,7332113292,1048237388,18173414772,23219650510,22052816758,7214820859,1222017472,6091659636,96420986]⟩,⟨[fr182,fr15,fr16,fr61,fr51,fr47,fr17,fr6,fr185,fr187,fr23,fr36,fr8,fr10,fr11,fr32,fr18,fr19],[12,3927676715,13344645744,2284497502,85167438,10241683852,1973428152,45825655068,85167438,164452826,3144712164,23892598006,40139764952,85481561640,13769951572,7072363499,21996339876,3666052416]⟩,⟨[fr182,fr15,fr1,fr16,fr51,fr3,fr26,fr17,fr6,fr185,fr7,fr23,fr36,fr8,fr10,fr11,fr42,fr43],[4,1245370518,1157117136,4448215248,192841972,1315622608,11186100340,657809384,15275218356,192841972,7332113292,1048237388,15428649640,5751018520,27178231272,14850132204,4812856369,1222017472]⟩]
private theorem frk7:FQ.allOk 17 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr204,fr15,fr1,fr45,fr61,fr46,fr51,fr30,fr2,fr26,fr17,fr6,fr205,fr7,fr23,fr48,fr206,fr43,fr207],[6,4751693825,58228295057,587428340,74651946472,20961527184,42583719,14034192382,7259751212,35018923026,986714076,22912827534,42583719,10998169938,1572356082,17322207155,82226413,1833026208,16892402319]⟩,⟨[fr204,fr15,fr1,fr45,fr61,fr51,fr30,fr2,fr3,fr26,fr17,fr6,fr58,fr205,fr7,fr23,fr48,fr43,fr208],[1,271518603,5567718851,1735063438,6057809046,1795004425,681136316,2847117250,328905652,5672034345,164452346,1681591680,2137212909,48210493,1833028323,262059347,4503817067,305504368,1746793932]⟩,⟨[fr204,fr15,fr1,fr45,fr61,fr51,fr2,fr26,fr17,fr6,fr58,fr205,fr7,fr23,fr48,fr206,fr56,fr19,fr207],[6,4691852899,37326608799,7574604068,46703243560,42583719,14246926940,35018923026,986714076,8818794226,14094033308,42583719,10998169938,1572356082,31356399537,82226413,1746793932,1833026208,9845385665]⟩,⟨[fr204,fr15,fr1,fr45,fr61,fr51,fr30,fr2,fr3,fr26,fr17,fr6,fr58,fr205,fr7,fr23,fr48,fr19,fr208],[1,271518603,5567718851,1735063438,6057809046,1795004425,681136316,2847117250,328905652,5672034345,164452346,1681591680,2137212909,48210493,1833028323,262059347,4503817067,305504368,1746793932]⟩,⟨[fr204,fr15,fr1,fr45,fr61,fr51,fr2,fr3,fr26,fr17,fr58,fr205,fr7,fr209,fr59,fr48,fr60,fr12,fr19],[1,533577950,9643571359,1152798794,7968676902,48210493,2264852606,328905652,5672034345,164452346,3818804589,48210493,1833028323,418190720,1811996184,5603144103,(-291132322),262059347,305504368]⟩,⟨[fr204,fr15,fr1,fr45,fr61,fr51,fr2,fr3,fr26,fr17,fr58,fr205,fr7,fr23,fr209,fr59,fr48,fr62,fr19],[1,562650925,9643571359,1152798794,7968676902,48210493,2264852606,328905652,5672034345,164452346,3818804589,48210493,1833028323,262059347,418190720,1811996184,5603144103,291132322,305504368]⟩,⟨[fr204,fr15,fr45,fr221,fr2,fr222,fr3,fr31,fr4,fr17,fr58,fr7,fr70,fr71,fr82,fr83,fr223,fr34],[1,2135,179197019,1903408940,1291250831,48210493,328905652,2342279409,3329754936,164452346,3818804589,1833028323,(-383769485),1401216608,262059347,305504368,1811996184,15150875851]⟩,⟨[fr204,fr15,fr1,fr45,fr61,fr2,fr222,fr3,fr26,fr17,fr58,fr7,fr70,fr71,fr82,fr83,fr223,fr226],[1,2135,8124037624,959956822,4794282688,2072010634,48210493,328905652,5672034345,164452346,3818804589,1833028323,(-1164529288),2181976411,262059347,305504368,1811996184,5233163876]⟩,⟨[fr204,fr15,fr45,fr221,fr2,fr222,fr31,fr4,fr17,fr58,fr7,fr70,fr71,fr82,fr83,fr223,fr33,fr34],[1,2135,179197019,1903408940,1291250831,48210493,2342279409,3329754936,164452346,3818804589,1833028323,(-383769485),1401216608,262059347,305504368,1811996184,328905652,15150875851]⟩,⟨[fr204,fr15,fr45,fr61,fr51,fr30,fr221,fr222,fr3,fr26,fr17,fr6,fr7,fr213,fr235,fr102,fr19,fr103,fr12],[4,1392631512,22543849636,15800982416,2127937276,3816011444,3620611618,192841972,1315622608,22688137380,657809384,15275218356,7332113292,8724736344,(-15623969718),13496032442,1222017472,1439465665,1048237388]⟩,⟨[fr204,fr15,fr45,fr61,fr51,fr30,fr222,fr3,fr26,fr52,fr17,fr6,fr7,fr23,fr213,fr235,fr102,fr19,fr105],[10,7219003097,59980235708,46743679276,1699231572,16781251846,482104930,3289056520,34996673742,7241223236,1644523460,38188045890,18330283230,2620593470,32673675714,(-44490841722),35550386914,3055043680,4503817067]⟩,⟨[fr204,fr15,fr45,fr61,fr51,fr30,fr222,fr3,fr26,fr52,fr17,fr6,fr7,fr213,fr235,fr102,fr19,fr60,fr12],[10,5335779500,59980235708,46743679276,1699231572,16781251846,482104930,3289056520,34996673742,7241223236,1644523460,38188045890,18330283230,32673675714,(-44490841722),35550386914,3055043680,4503817067,2620593470]⟩,⟨[fr204,fr15,fr45,fr61,fr51,fr30,fr222,fr3,fr26,fr17,fr6,fr7,fr23,fr235,fr107,fr236,fr102,fr77,fr237],[112,25165256683,397319763932,233033835392,84096597348,295472809176,5399575216,36837433024,635267846640,18418662752,427706113968,205299172176,29350646864,(-255911544292),169302431002,29706649498,260934895438,34216489216,(-18171967849)]⟩,⟨[fr204,fr15,fr45,fr30,fr222,fr3,fr26,fr4,fr191,fr6,fr58,fr7,fr235,fr107,fr236,fr102,fr108,fr238,fr12],[5,643459741,6668908016,14467705891,241052465,1644528260,23118312391,5241859334,822261730,841341462,18252681483,9165141615,(-4267329957),17003723853,341665617,6114588538,1527521840,(-3578393926),1310296735]⟩,⟨[fr204,fr15,fr45,fr61,fr30,fr2,fr222,fr35,fr52,fr17,fr6,fr7,fr23,fr213,fr235,fr102,fr67,fr110,fr34],[30,4271728647,156619841138,116910171842,73664621524,23320865986,1446314790,9867169560,50142230410,4933570380,114564137670,54990849690,7861780410,98021027142,(-133472525166),83330294756,9165131040,13511451201,99892326510]⟩,⟨[fr204,fr45,fr222,fr3,fr47,fr26,fr17,fr6,fr7,fr23,fr213,fr209,fr235,fr102,fr67,fr110,fr120,fr128,fr247],[25,99700208192,1205262325,8222641300,164795408132,306596266757,4111308650,95470114725,45825708075,6551483675,15311439065,16358436034,(-78040729195),63750776746,7637609200,(-1303052602),(-14289952449),83436756188,42189196507]⟩,⟨[fr204,fr45,fr61,fr30,fr222,fr3,fr26,fr17,fr6,fr7,fr23,fr213,fr235,fr102,fr67,fr110,fr120,fr250,fr132],[14,78903473726,55303438456,23180361619,674946902,4604679128,79408480830,2302332844,53463264246,25662396522,3668830858,42325763082,(-60578486952),47236113547,4277061152,6020561984,(-13342373405),1964864313,2847819098]⟩,⟨[fr204,fr15,fr16,fr61,fr30,fr26,fr52,fr191,fr58,fr7,fr107,fr251,fr236,fr223,fr19,fr112,fr12,fr252,fr38],[46,10969496122,51154475352,46672965912,141488162072,135898318364,34279478242,7564807916,175665011094,84319302858,211647901867,41470105261,5208752312,228397236260,14053200928,(-83225158174),12054729962,2217682678,24788628212]⟩,⟨[fr204,fr15,fr16,fr61,fr30,fr222,fr52,fr191,fr58,fr7,fr107,fr251,fr236,fr223,fr19,fr112,fr12,fr252,fr115],[1620,3258204513272,1801527175440,733221206700,10909605467944,48499489980,2964226850700,266412800520,6186463434180,2969505883260,8438554504005,681501539607,849935502260,2261697967468,494917076160,(-2445978061980),424536142140,29601508680,4792826113698]⟩,⟨[fr204,fr15,fr16,fr61,fr30,fr26,fr52,fr191,fr58,fr7,fr107,fr251,fr236,fr223,fr19,fr112,fr12,fr252,fr253],[46,10969496122,51154475352,53139564576,135021563408,166075778796,40746076906,7564807916,175665011094,84319302858,200870237427,43625638149,7364285200,228397236260,14053200928,(-83225158174),12054729962,2217682678,24788628212]⟩,⟨[fr204,fr15,fr16,fr52,fr191,fr58,fr205,fr7,fr107,fr251,fr236,fr223,fr19,fr112,fr12,fr252,fr34,fr122,fr123],[324,153519905016,360305435088,592845370140,53282560104,1237292686836,9699897996,593901176652,498086499253,286696951987,166753801120,1066859367084,98983415232,(-508595408388),84907228428,5920301736,4905141847532,916095984054,554039957172]⟩,⟨[fr204,fr16,fr30,fr52,fr17,fr58,fr205,fr7,fr235,fr107,fr236,fr223,fr19,fr112,fr12,fr252,fr34,fr122,fr29],[54,60050905848,124626257368,98807561690,8880426684,206215447806,1616649666,98983529442,342837781609,71430754451,145031702951,203396545350,16497235872,(-84765901398),14151204738,986716956,863858289620,6382654539,101220419546]⟩,⟨[fr204,fr16,fr61,fr30,fr52,fr17,fr58,fr205,fr7,fr235,fr236,fr223,fr19,fr112,fr12,fr252,fr34,fr122,fr116],[270,300254529240,791825115534,51685251232,494037808450,44402133420,1031077239030,8083248330,494917647210,2357065698104,939450778108,1445567253456,82486179360,(-495260261441),70756023690,4933584780,4956081421586,389067044950,285723017804]⟩,⟨[fr204,fr15,fr16,fr30,fr52,fr191,fr58,fr205,fr7,fr107,fr236,fr223,fr19,fr112,fr12,fr252,fr118,fr169,fr117],[162,79224415064,180152717544,1320208137508,296422685070,26641280052,618646343418,4849948998,296950588326,862185980568,83376900560,(-39964220432),49491707616,(-159142797291),42453614214,2960150868,575463193494,103599649026,380619627612]⟩,⟨[fr204,fr16,fr61,fr30,fr52,fr17,fr58,fr205,fr7,fr235,fr107,fr236,fr223,fr19,fr112,fr12,fr252,fr34,fr119],[54,60050905848,101220419546,124626257368,98807561690,8880426684,206215447806,1616649666,98983529442,342837781609,71430754451,145031702951,203396545350,16497235872,(-84765901398),14151204738,986716956,762637870074,6382654539]⟩,⟨[fr204,fr15,fr16,fr61,fr51,fr3,fr52,fr17,fr58,fr7,fr235,fr107,fr223,fr19,fr112,fr12,fr114,fr254,fr115],[2,5455075254,2224107624,9507903983,6690794505,657811304,3781356230,328904692,7637609178,3666056646,(-782223984),5934885687,2059544400,611008736,(-3136380208),524118694,9207821821,48210493,7949315890]⟩,⟨[fr204,fr16,fr35,fr52,fr17,fr58,fr7,fr209,fr235,fr107,fr223,fr19,fr112,fr12,fr114,fr254,fr34,fr122,fr116],[42,46706260104,13814037384,70199122574,6906998532,160389792738,76987189566,85944555450,67847547504,141794754620,211798934736,12831183456,(-74862638035),11006492574,127922466548,1012420353,119723957370,49892505146,35994614668]⟩,⟨[fr204,fr16,fr61,fr30,fr3,fr52,fr17,fr58,fr7,fr107,fr223,fr19,fr112,fr12,fr114,fr254,fr34,fr117,fr118],[2,2224107624,223357954,6876717566,657811304,3781356230,328904692,7637609178,3666056646,8467480700,3623992368,611008736,(-2487942327),524118694,3299251300,48210493,5062736498,2593751524,3008892414]⟩,⟨[fr204,fr16,fr61,fr3,fr35,fr52,fr17,fr58,fr7,fr235,fr107,fr223,fr19,fr112,fr12,fr114,fr254,fr34,fr119],[8,8896430496,10756239662,1862947841,768297375,14613226670,1315618768,30550436712,14664226584,7781254572,29194618002,30058478616,2444034944,(-12545520832),2096474776,20466061522,192841972,22332499266,933187964]⟩,⟨[fr204,fr15,fr16,fr61,fr30,fr35,fr52,fr17,fr58,fr7,fr107,fr223,fr19,fr112,fr12,fr114,fr254,fr171,fr118],[6,11671881858,6672322872,7135705826,31042652486,1973433912,10028446082,986714076,22912827534,10998169938,34499319280,10871977104,1833026208,(-9409140624),1572356082,8582131292,144631479,(-25033685974),16807931814]⟩,⟨[fr204,fr1,fr16,fr35,fr191,fr58,fr7,fr235,fr107,fr223,fr19,fr112,fr12,fr254,fr171,fr120,fr172,fr119,fr255],[10,1904246564,11120538120,3289056520,1644523460,38188045890,18330283230,40425660498,72308880166,98971282836,3055043680,(-25914931801),2620593470,241052465,(-58052396754),36370612388,50142230410,52331638760,40932123044]⟩,⟨[fr204,fr1,fr16,fr30,fr35,fr52,fr17,fr58,fr7,fr235,fr107,fr223,fr19,fr112,fr12,fr114,fr254,fr256,fr127],[6,11227179258,6672322872,52360881822,1973433912,10028446082,986714076,22912827534,10998169938,(-7936222884),32008879964,(-5000468664),1833026208,(-4818419353),1572356082,645908408,144631479,18362885084,22253715382]⟩]
private theorem frk8:FQ.allOk 18 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr204,fr1,fr16,fr30,fr35,fr191,fr58,fr7,fr235,fr107,fr223,fr19,fr112,fr12,fr254,fr171,fr120,fr172,fr128],[2,2427455465,2224107624,10233030761,657811304,328904692,7637609178,3666056646,1945313643,12415169881,7514619654,611008736,(-3136380208),524118694,48210493,(-3424054742),1134304021,10028446082,233296991]⟩,⟨[fr204,fr15,fr16,fr30,fr35,fr52,fr17,fr58,fr7,fr235,fr107,fr236,fr223,fr19,fr112,fr12,fr257,fr258,fr34],[6,466593982,6672322872,30810396345,1973433912,10028446082,986714076,22912827534,10998169938,39757453558,6216626594,17077404810,22077264980,1833026208,(-9409140624),1572356082,3567852913,144631479,110275404381]⟩,⟨[fr204,fr15,fr1,fr16,fr30,fr35,fr191,fr58,fr7,fr235,fr107,fr223,fr19,fr112,fr12,fr258,fr171,fr120,fr172],[6,466593982,9941698984,6672322872,37184242416,1973433912,986714076,22912827534,10998169938,5602643938,40371436214,22077264980,1833026208,(-9409140624),1572356082,144631479,(-19883240930),6062244652,30085338246]⟩,⟨[fr204,fr15,fr16,fr61,fr30,fr35,fr26,fr52,fr17,fr58,fr7,fr107,fr251,fr236,fr223,fr19,fr112,fr12,fr259],[46,10969496122,51154475352,100238014176,56875556316,15129659992,129529112830,33708382352,7564807916,175665011094,84319302858,199991715157,43801342603,7539989654,228397236260,14053200928,(-83225158174),12054729962,2217682678]⟩,⟨[fr204,fr15,fr45,fr51,fr30,fr222,fr3,fr26,fr17,fr6,fr58,fr205,fr7,fr23,fr107,fr236,fr102,fr19,fr174],[1272,227039455333,1227883304580,600643950600,4679007098180,37695447702,418367989344,7214827686840,209183384112,226105557856,4631413879352,23628299394,2331612026856,333339489384,4226708541906,632741175976,1321207876722,388601556096,(-1074771737235)]⟩,⟨[fr204,fr15,fr45,fr30,fr222,fr3,fr26,fr4,fr17,fr58,fr205,fr7,fr23,fr235,fr107,fr236,fr102,fr19,fr175],[952,322773050088,1075696187292,2973960477572,38767699262,313118180704,4663626396792,736150299648,156558633392,3635501968728,7128690074,1745042963496,249480498344,(-467416514584),3269066041702,197546834500,1067185708158,290840158336,744099558397]⟩,⟨[fr204,fr15,fr45,fr61,fr2,fr222,fr3,fr26,fr4,fr17,fr7,fr23,fr235,fr260,fr107,fr102,fr261,fr231,fr25],[4,1203992600,11577953201,20248708371,5208033775,192841972,1315622608,7164549213,15523588167,657809384,7332113292,1048237388,(-5409067337),7226005274,5647896883,5409067337,(-3570149938),(-15275218356),1222017472]⟩,⟨[fr204,fr15,fr45,fr61,fr30,fr222,fr3,fr26,fr4,fr191,fr7,fr23,fr235,fr260,fr107,fr102,fr233,fr234,fr25],[1,4200067632,4196496744,4089073341,712702063,48210493,328905652,3805847810,1866186535,164452346,1833028323,262059347,(-2489822932),408543532,1151572532,2654275278,(-1894714817),1272934863,305504368]⟩,⟨[fr204,fr15,fr45,fr61,fr30,fr221,fr222,fr3,fr26,fr17,fr58,fr7,fr23,fr235,fr260,fr107,fr102,fr99,fr25],[1,12179890452,4196496744,2222886806,1041606755,1537281843,48210493,328905652,5672034345,164452346,322250217,1833028323,262059347,(-2654275278),244091186,1151572532,2654275278,3496554372,305504368]⟩]
private theorem frk9:FQ.allOk 18 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr210,fr15,fr45,fr61,fr51,fr30,fr2,fr211,fr3,fr26,fr17,fr6,fr212,fr7,fr213,fr64,fr214,fr215,fr67,fr216],[1180,1822023594973,1988364853416,3132651376728,5292055204080,6132997492796,3300588351576,14752500856,388108669360,6693000527100,194053768280,4506189415020,42135880884,2162973421140,3855493734252,1062900827812,309230029460,1003249801339,360495154240,1312479830799]⟩,⟨[fr210,fr15,fr45,fr61,fr51,fr30,fr2,fr3,fr26,fr17,fr6,fr212,fr7,fr213,fr70,fr71,fr214,fr215,fr67,fr217],[2,3076508627,2305597588,7860010956,96420986,10369906766,4529705212,657811304,11344068690,328904692,7637609178,96420986,3666056646,9485235314,(-2329058576),4456862144,524118694,4662590521,611008736,5186709215]⟩,⟨[fr210,fr15,fr45,fr61,fr51,fr30,fr2,fr211,fr3,fr26,fr17,fr6,fr212,fr7,fr213,fr64,fr218,fr76,fr77,fr216],[1180,1848994131574,1988364853416,3132651376728,5292055204080,6132997492796,3300588351576,14752500856,388108669360,6693000527100,194053768280,4506189415020,42135880884,2162973421140,3855493734252,1062900827812,1312479830799,309230029460,360495154240,1312479830799]⟩,⟨[fr210,fr15,fr1,fr45,fr61,fr51,fr30,fr2,fr3,fr26,fr17,fr6,fr212,fr7,fr213,fr70,fr218,fr76,fr77,fr217],[2,4616916416,4456862144,2305597588,16773735244,96420986,10369906766,4529705212,657811304,11344068690,328904692,7637609178,96420986,3666056646,18398959602,(-2329058576),7415140287,524118694,611008736,7415140287]⟩,⟨[fr210,fr15,fr45,fr51,fr30,fr2,fr211,fr3,fr26,fr4,fr17,fr6,fr219,fr7,fr64,fr71,fr214,fr220,fr80,fr216],[584,321841804393,927356346944,1644193825716,3042799012776,1576795773152,24150076292,160042087808,3315118773152,13368690808,96040170064,2230181879976,1334950540,1070488540632,208022056476,1523352172340,153042658648,258005797781,178414550912,411048456429]⟩,⟨[fr210,fr15,fr1,fr45,fr61,fr51,fr30,fr2,fr3,fr26,fr17,fr6,fr212,fr7,fr213,fr70,fr214,fr220,fr80,fr217],[2,1478837281,4456862144,2305597588,16773735244,96420986,10369906766,4529705212,657811304,11344068690,328904692,7637609178,96420986,3666056646,18398959602,(-2329058576),524118694,6891021593,611008736,7415140287]⟩,⟨[fr210,fr15,fr45,fr51,fr30,fr2,fr211,fr3,fr26,fr17,fr58,fr212,fr7,fr64,fr71,fr12,fr214,fr227,fr228,fr216],[17,48819063674,26876074794,49693580256,88799208424,45780989598,655000913,5591396084,96424583865,2795689882,64919678013,164577468,31161481491,6611168648,43509046899,2459906714,1995102185,68254070448,5193574256,12382250697]⟩,⟨[fr210,fr15,fr1,fr45,fr61,fr51,fr30,fr2,fr3,fr26,fr17,fr58,fr212,fr7,fr70,fr214,fr227,fr228,fr217,fr229],[2,1784345897,4456862144,2305597588,16773735244,96420986,10369906766,4529705212,657811304,11344068690,328904692,7637609178,96420986,3666056646,(-2329058576),524118694,3360552296,611008736,7415140287,5669004121]⟩,⟨[fr210,fr15,fr45,fr30,fr2,fr211,fr3,fr26,fr4,fr17,fr219,fr7,fr70,fr71,fr227,fr228,fr217,fr230,fr231],[657,1405017379368,692595677494,2718873641164,1423215031978,22388687085,141806158836,3044353966561,719315025368,108045191322,3095202272,1204299608211,(-765095742216),3225758573207,1103941429236,200716369776,401432739552,172172990979,(-2508954614973)]⟩,⟨[fr210,fr15,fr45,fr221,fr2,fr211,fr3,fr31,fr4,fr17,fr7,fr70,fr71,fr228,fr230,fr232,fr233,fr234,fr34],[1,6383,179197019,1903408940,1291250831,48210493,328905652,2342279409,3329754936,164452346,1833028323,(-383769485),1401216608,305504368,262059347,611008736,(-407341285),1272934863,15150875851]⟩,⟨[fr210,fr15,fr1,fr45,fr61,fr2,fr211,fr3,fr26,fr17,fr7,fr70,fr71,fr228,fr230,fr232,fr233,fr234,fr226],[1,6383,8124037624,959956822,4794282688,2072010634,48210493,328905652,5672034345,164452346,1833028323,(-1164529288),2181976411,305504368,262059347,611008736,(-407341285),1272934863,5233163876]⟩,⟨[fr210,fr15,fr45,fr221,fr2,fr211,fr31,fr4,fr17,fr7,fr70,fr71,fr228,fr230,fr232,fr233,fr234,fr33,fr34],[1,6383,179197019,1903408940,1291250831,48210493,2342279409,3329754936,164452346,1833028323,(-383769485),1401216608,305504368,262059347,611008736,(-407341285),1272934863,328905652,15150875851]⟩,⟨[fr210,fr15,fr45,fr30,fr2,fr211,fr3,fr26,fr4,fr17,fr58,fr219,fr7,fr70,fr71,fr228,fr217,fr230,fr99],[657,2207887052103,692595677494,2718873641164,1423215031978,22388687085,141806158836,3044353966561,719315025368,108045191322,1405013185737,3095202272,1204299608211,(-765095742216),3225758573207,200716369776,401432739552,172172990979,1103941429236]⟩]
private theorem frk10:FQ.allOk 19 frc10=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rA64y60p1 {P:ℤ} (hp:64≤P):Rules53 .a P ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.q.hi
  have B:=h.q.hc
  have D:=h.pay.pole.1
  have F:=h.q.hL
  have I:=h.q.he.2
  have J:=h.oddLimit
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 0 ζ A K D ue yn B M ezr erz kz kwz l y J
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 0 ζ lev A h.bi K D ue yn B ezr erz kz l qz y J
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 1 ζ lev A h.bi h.q.he.1 D ur yn B M F ezr erz t y J
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 2 ζ lev A K D uv ur yn B F erz kz t qz y J
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 3 ζ lev A K D uv ur yn B M F erz kz t y J
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s0x s1x
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk3 0 ζ lev A I K uk B M F kz kwz t y s0x s1x1
   ·rcases splitGap53 h.q.hp (by decide) (7) with s1x|s1x
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk3 1 ζ lev A h.bi ut uk B M F ez kz kwz t y s1x
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk3 2 ζ A h.bi ut uk B M F ez kz kwz t y s0x s1x
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 1 ζ lev A I K ut uv uk B M F kz t y s0x1 s0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 1 ζ lev A I K ut uv uk B M F kz t y s0x1 s0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 1 ζ lev A I K ut uv uk B M F kz t y s0x1 s0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 1 ζ lev A I K ut uv uk B M F kz t y s0x1 s0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 1 ζ lev A I K ut uv uk B M F kz t y s0x1 s0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk3 3 ζ lev A I K D ue B F ezr kz kwz t qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk3 4 ζ lev A I K D uv uk B M F kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hL
  have F:=h.oddLimit
  have I:=h.q.hc
  have J:=h.b0
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 2 ζ lev B J h.q.hK h.q.he.2 K A un uv I M D her y s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 4 ζ lev B J h.q.ha h.q.he.2 K A uv av I cm M D her y s0x
  ·rcases hf with s0x|s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 3 ζ lev B J K A un uv I cm M D her t y s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 5 ζ lev B J h.q.ha K A uv av I cm M D her t y s0x
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 0 ζ lev B J K A un uv yn cm M gr her t l y F
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 1 ζ lev B J h.q.hv.2 K A uv yn cm M D gr her t y F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.b0
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=B;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 2 ζ lev B F N D I A av uk K J hg hs lmu t y s0x
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 6 ζ lev B F D I A uv K J hg hk rv lmu t y s0x
   ·rcases nu with s0x|s0x
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 3 ζ lev B F N D I A av uk K J hg hs t l y s0x
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 7 ζ lev B F D I A uv K J hg hk rv t l y s0x
   ·rcases nu with s0x|s0x
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 4 ζ lev B F N D I A uv ue K cm J hs lmu t y s0x
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 8 ζ lev B F D I A uv K J hg hk rv lmu t y s0x
   ·rcases h.fix with s0x|⟨s0x,s0x1,s0x2⟩
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 4 ζ lev B F I A uk ue cm J hk rv l y g s1x
     ·have s1x6:1≤e:=by have:=B;omega
      have s1x7:=hv s1x
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 5 ζ lev B F D I ut ue cm J hk rv l y g s1x7
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 6 ζ lev B F I uv ue cm J hk rv l y g s0x s0x1
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 5 ζ lev B F N D I A uv ue cm J hs hL lmu g y s0x
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 9 ζ lev B F D I A uv cm J hk rv lmu g y s0x s1x
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 lev g s2x
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 10 ζ lev B F D I A uv ue J hk rv g y s0x s1x s2x1
     ·rcases h.fix with s3x|⟨s3x,s3x1,s3x2⟩
      ·rcases h.vCases with s4x|⟨s4x,s4x1,s4x2,s4x3,s4x4,s4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 11 ζ lev B F I A uk ue J hk rv y s0x s1x s2x s2x1 s4x
       ·have s4x6:1≤e:=by have:=B;omega
        have s4x7:=hv s4x
        exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 12 ζ lev B F D I ut ue J hk rv y s1x s1x1 s2x s2x1 s4x7
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 13 ζ lev B F I uv ue J hk rv y s0x s1x s2x s2x1 s3x s3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 14 ζ lev B F D I A uv ue cm J hk rv y s0x s1x s2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.cz
  have I:=h.q.ha
  have J:=h.bi
  have K:=h.q.hp
  have M:=h.q.hc
  have N:=h.q.hL
  have Q:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 15 ζ lev Q D ut uv av uk M F hg high.eq lm la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 16 ζ lev B Q D h.q.hs ut uv av M F N hg high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 17 ζ lev Q D h.q.hs um ut uv av M F hg high.eq la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 18 ζ lev B Q D A ut uv av M F N hg high.eq lm la y
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 19 ζ lev Q A uv uk ur ue M cm F high.eq high.w2 lm la y l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 20 ζ lev B Q h.q.hv.1 D h.so ut av M F N hg high.eq la y t
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s0x s1x
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 21 ζ lev B J I D av cm F high.eq lm g y t l s0x s1x1
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases splitGap53 K (by decide) (20) with s2x|s2x
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 22 ζ lev J I ut av cm F high.w2 high.w5 lm g y t l s0x2 s2x
      ·rcases step53 k (53) with s3x|s3x
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 23 ζ lev B J A av cm F high.eq high.w2 lm g y t l s0x2 s3x
       ·rcases splitGap53 K (by decide) (21) with s4x|s4x
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 24 ζ B J I A av cm F high.w2 lm g y t l s0x2 s3x s4x
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 25 ζ B J I A av cm F high.eq lm g y t l s0x2 s1x s4x
     ·have s1x6:1≤e:=by have:=B;omega
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 26 ζ lev B J ut av cm F high.w2 high.w5 g y t l s0x2 s1x1 s1x6
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases splitGap53 K (by decide) (20) with s2x|s2x
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 27 ζ lev J I D A av cm F high.w2 high.w5 lm g y t l s2x
      ·rcases step53 w (85) with s3x|s3x
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 28 ζ lev B J I A av M F high.w2 lm y t l s1x s2x s3x
       ·rcases step53 i 0 with s4x|s4x
        ·rcases splitGap53 K (by decide) (21) with s5x|s5x
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 29 ζ J I D A av cm F high.eq lm g y t l s1x s3x s5x
         ·rcases step53 w (89) with s6x|s6x
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 30 ζ B J I A av cm F high.eq lm g y t l s1x s5x s6x
          ·rcases splitGap53 K (by decide) (22) with s7x|s7x
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 31 ζ J I D A av cm F high.eq lm g y t l s1x s6x s7x
           ·rcases step53 w (93) with s8x|s8x
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 0 ζ B J I A av cm F high.eq lm g y t l s1x s7x s8x
            ·rcases splitGap53 K (by decide) (23) with s9x|s9x
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 1 ζ J I D A av cm F high.eq lm g y t l s1x s8x s9x
             ·rcases step53 w (97) with s10x|s10x
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 2 ζ B J I A av cm F high.eq lm g y t l s1x s9x s10x
              ·rcases splitGap53 K (by decide) (24) with s11x|s11x
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 3 ζ J I D A av cm F high.eq lm g y t l s1x s10x s11x
               ·rcases step53 w (101) with s12x|s12x
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 4 ζ B J A av cm F high.eq high.w2 lm g y t l s1x s11x s12x
                ·rcases splitGap53 K (by decide) (25) with s13x|s13x
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 5 ζ J I D A av cm F high.eq lm g y t l s1x s12x s13x
                 ·rcases step53 w (105) with s14x|s14x
                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 6 ζ B J A av cm F high.eq high.w2 lm g y t l s1x s13x s14x
                  ·rcases splitGap53 K (by decide) (26) with s15x|s15x
                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 7 ζ J I D A av cm F high.eq lm g y t l s1x s14x s15x
                   ·rcases step53 w (109) with s16x|s16x
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 8 ζ B J A av cm F high.eq high.w2 lm g y t l s1x s15x s16x
                    ·rcases splitGap53 K (by decide) (27) with s17x|s17x
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 9 ζ J I D A av cm F high.eq lm g y t l s1x s16x s17x
                     ·rcases step53 w (113) with s18x|s18x
                      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 10 ζ B J ut av cm F high.eq high.w2 lm g y t l s1x s17x s18x
                      ·rcases splitGap53 K (by decide) (28) with s19x|s19x
                       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 11 ζ J I D A av cm F high.eq lm g y t l s1x s18x s19x
                       ·rcases step53 w (117) with s20x|s20x
                        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 12 ζ B J ut av cm F high.eq high.w2 lm g y t l s1x s19x s20x
                        ·rcases splitGap53 K (by decide) (29) with s21x|s21x
                         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 13 ζ J I D A av cm F high.eq lm g y t l s1x s20x s21x
                         ·rcases step53 w (121) with s22x|s22x
                          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 14 ζ B J ut av cm F high.eq high.w2 lm g y t l s1x s21x s22x
                          ·rcases splitGap53 K (by decide) (30) with s23x|s23x
                           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 15 ζ J I D A av cm F high.eq lm g y t l s1x s22x s23x
                           ·rcases step53 w (125) with s24x|s24x
                            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 16 ζ B J ut av cm F high.eq high.w2 lm g y t l s1x s23x s24x
                            ·rcases splitGap53 K (by decide) (31) with s25x|s25x
                             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 17 ζ J I D A av cm F high.eq lm g y t l s1x s24x s25x
                             ·rcases step53 w (129) with s26x|s26x
                              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 18 ζ B J ut av cm F high.eq high.w2 lm g y t l s1x s25x s26x
                              ·rcases splitGap53 K (by decide) (32) with s27x|s27x
                               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 19 ζ J I D A av cm F high.eq lm g y t l s1x s26x s27x
                               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 20 ζ B J I D A av cm F high.eq lm g y t l s1x s27x
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 21 ζ lev J D A uv av cm F high.w2 high.w5 lm g y t l s4x
     ·have s1x6:1≤e:=by have:=B;omega
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 7 ζ lev B J D ut cm F high.w2 high.w5 g y t l s1x s1x5
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 22 ζ lev B J ut av cm F high.w2 high.w5 lm g y t l s0x s0x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 22 ζ lev B J ut av cm F high.w2 high.w5 lm g y t l s0x s0x1
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 23 ζ lev B Q D A uv av cm F N high.w2 high.w5 lm la y7 eq7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 24 ζ lev B Q D A uv av cm F N high.w2 high.w5 lm la y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 25 ζ lev B Q h.so A uv uk ue F N high.eq high.w2 la g cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 26 ζ lev B Q h.so A uv uk ue F N high.eq high.w2 la g cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 27 ζ lev B Q h.so A uv uk ue cm F N high.eq high.w2 la cg y
theorem rA64y60p2 {P:ℤ} (hp:64≤P):Rules53 .a P ⟨9545786838,8433733026,-23118312391,5308550556,6250610999,-5343127533,-907481346,164452346,3818804589,109963657,48210493,960,-5630800773,1833028323,262059347,0,305504368⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hL
  have F:=h.pay.floor
  have I:=h.q.he.1
  have J:=h.q.hv.2
  have K:=h.bi
  have M:=h.oddLimit
  have N:=h.cz
  have Q:=h.q.hi
  have R:=h.pay.pos
  have S:=h.q.ha
  have U:=h.q.he.2
  have V:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 28 ζ Q K I R A un yn B N ezr erz kz l y M
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 6 ζ lev Q K R A un yn B ezr erz kz t l qz y M
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 7 ζ lev K J S I uv yn B F N D ezr erz t y M s0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 8 ζ lev K J I un yn B rb N D ezr erz ar t y s0x s0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 9 ζ lev K I A un yn B rb N D ezr erz ar t y M s0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 10 ζ lev K I A un yn ay B rb N D ezr erz ar t y s0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 11 ζ lev Q K J S I A yn B N D ezr erz t y M s0x3
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 12 ζ lev K J h.q.hr I A ay B N D ezr erz ar t y s0x3 s1x
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 13 ζ lev K J h.q.hr S I R yn B N D ezr erz t y s0x s1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 14 ζ lev Q K I A un ay B N D ezr erz ar t y s0x3 s1x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 15 ζ lev Q K J I A un ay B N D ezr erz ar t y s0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 16 ζ lev K J S uv yn B F rb D ezr erz kz t qz y M
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 17 ζ lev K J S I uv yn B F rb N D ezr erz t y M
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s0x s1x
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 18 ζ lev Q K V R uk yn B N D ez kwz t y s0x s1x1
   ·rcases splitGap53 h.q.hp (by decide) (7) with s1x|s1x
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 19 ζ lev Q K R ut av ay B N D ez kz kwz t y s0x s1x
    ·rcases h.neg hz with s2x|⟨s2x,s2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 20 ζ Q K R ut uk yn B N D ez kz t y s0x s1x s2x
     ·rcases splitGap53 h.q.hp (by decide) (8) with s3x|s3x
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 21 ζ lev Q K R ut av ay B N D ez t y s0x s2x s2x1 s3x
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 22 ζ Q K R ut uv av ay B N D ez kz t y s0x s2x1 s3x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 23 ζ lev K U A uv ay B F N D ez kz kwz t y s0x1 s0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 23 ζ lev K U A uv ay B F N D ez kz kwz t y s0x1 s0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 23 ζ lev K U A uv ay B F N D ez kz kwz t y s0x1 s0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 24 ζ lev K U A uv ay B F N D ez kz kwz t y s0x1 s0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 25 ζ lev K U V A uv ay B N D ez kz kwz t y s0x1 s0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 26 ζ lev K J S un yn B F rb D ez ezr kz kwz t qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 27 ζ lev Q K S A uv yn B F N D ez ezr kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.floor
  have B:=h.pay.pole.1
  have D:=h.q.hv.2
  have F:=h.q.hi
  have I:=h.q.ha
  have J:=h.q.hL
  have K:=h.q.he.2
  have M:=h.q.hc
  have N:=h.b0
  have Q:=h.so
  have R:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 0 ζ lev F N D h.q.hK I K Q uv yn M A R J her lf y s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 1 ζ lev F N D I K Q B uv yn M cm A R J her y s0x
  ·rcases hf with s0x|s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 2 ζ lev F N D I Q uv yn M cm A R J her lf t y s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 3 ζ lev F N D I K Q B uv yn M cm A R J her y s0x
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 4 ζ lev F N D I Q B uv yn cm A R ie gr her t l y
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 5 ζ lev F N D I Q B uv yn cm A R J ie gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hv.2
  have I:=h.pay.floor
  have J:=h.b0
  have K:=h.so
  have N:=h.cz
  have Q:=h.q.hi
  have R:=h.q.ha
  have S:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=Q;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 0 ζ lev J F R D K B A uv yn S I N hg hs lmu t y s0x
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 1 ζ lev J F R D K A uv yn S I N hg hk rv lmu t y s0x
   ·rcases nu with s0x|s0x
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 2 ζ lev J F R D K B A uv yn S I N hg hs t l y s0x
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 3 ζ lev Q J F R D K A uv yn S I N hg hk t l y s0x
   ·rcases nu with s0x|s0x
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 4 ζ lev J R D K B A uv ue yn S rb N hs rv lmu t y s0x
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 5 ζ lev Q J F R D K A uv yn S I N hg hk lmu t y s0x
   ·rcases h.fix with s0x|⟨s0x,s0x1,s0x2⟩
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 6 ζ lev J re K B A uk ue yn cm N hk rv l y g s1x
     ·have s1x6:1≤e:=by have:=Q;omega
      have s1x7:=hv s1x
      rcases splitGap53 h.q.hp (by decide) (0) with s2x|s2x
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 D s1x7 s2x
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 7 ζ lev Q J F K B A uv yn cm N hk rv l y g s2x
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 8 ζ lev J re K B uk ue yn cm N hk rv l y g s0x s0x1
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 6 ζ lev J R D K B A uv yn cm I N hs rv hL lmu g y s0x
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 7 ζ lev Q J F R D K A uv yn cm I N hk lmu g y s0x s1x
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 lev g s2x
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 8 ζ lev J D K B A uv ue yn rb N hk rv g y s0x s1x s2x1
     ·rcases h.fix with s3x|⟨s3x,s3x1,s3x2⟩
      ·rcases h.vCases with s4x|⟨s4x,s4x1,s4x2,s4x3,s4x4,s4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 9 ζ lev J re K B A uk ue yn N hk rv y s1x s1x1 s2x s2x1 s4x
       ·have s4x6:1≤e:=by have:=Q;omega
        have s4x7:=hv s4x
        rcases splitGap53 h.q.hp (by decide) (0) with s5x|s5x
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 D s4x7 s5x
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 10 ζ lev Q J F K B A uv yn N hk rv y s1x s1x1 s2x s2x1 s5x
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 11 ζ lev J re K B uk ue yn N hk rv y s1x s1x1 s2x s2x1 s3x s3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 12 ζ lev J D K B A uv ue yn cm rb N hk rv y s0x s1x s2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.q.he.2
  have B:=h.pay.pole.1
  have D:=h.pay.pos
  have F:=h.q.hv.2
  have I:=h.cz
  have J:=h.pay.floor
  have K:=h.q.hc
  have M:=h.q.hL
  have N:=h.bi
  have Q:=h.b0
  have R:=h.q.hp
  have S:=h.q.hi
  have U:=h.q.ha
  have V:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 9 ζ lev Q F U A re D B uv yn K I hg high.eq la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 10 ζ lev Q F U A D B uv av yn K I M hg high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 11 ζ lev Q F U A D B uv av yn K I hg high.eq la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 12 ζ lev Q F U A D B uv yn K I M high.eq high.w2 lm la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 13 ζ lev Q A D B uv ue ay K cm I high.eq high.w2 lm la y t l
   ·rcases V with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 14 ζ lev Q F A h.so D ut av yn K I M hg high.eq la y t s0x
    ·have s0x6:1≤e:=by have:=S;omega
     rcases splitGap53 R (by decide) (22) with s1x|s1x
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk2 0 lev A hg high.eq t s0x1 s0x3 s1x
     ·rcases step53 w (84) with s2x|s2x
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 15 ζ Q D B un uv yn K I M hg ie high.eq la y t s0x1 s1x s2x
      ·rcases splitGap53 R (by decide) (23) with s3x|s3x
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk2 1 A hg high.eq t s0x1 s0x3 s2x s3x
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 16 ζ Q F A D B uv yn K I M hg high.eq la y t s0x1 s0x3 s3x
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 17 ζ lev N F A uv av ay cm I high.w2 high.w5 lm g y t l s0x1 s1x
     ·rcases splitGap53 R (by decide) (20) with s2x|s2x
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 18 ζ lev N F A D av ay cm I high.w2 high.w5 lm g y t l s0x1 s2x
      ·rcases splitGap53 h.modT (by decide) (0) with s3x|s3x
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 19 ζ lev N F A uv av ay cm I high.w2 high.w5 lm g y t l s0x1 s3x
       ·rcases step53 w (85) with s4x|s4x
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 20 ζ lev N av ay cm J I high.w2 high.w5 lm g y t l s0x1 s1x1 s2x s4x
        ·rcases splitGap53 R (by decide) (21) with s5x|s5x
         ·rcases step53 i 0 with s6x|s6x
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 21 ζ N A av yn cm J I high.eq high.w2 lm g y t l s0x1 s1x1 s2x s6x
          ·rcases step53 k (53) with s7x|s7x
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 22 ζ N F A av yn cm J I high.eq lm g y t l s0x1 s1x1 s2x s7x
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 23 ζ lev N A av ay cm J I high.w2 lm g y t l s0x1 s5x s6x s7x
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 24 ζ N F A av yn cm J I high.eq high.w2 lm g y t l s0x1 s1x1 s5x
    ·rcases V with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases splitGap53 R (by decide) (20) with s2x|s2x
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 25 ζ lev N F U B av yn cm I high.eq high.w2 g y t l s0x2 s0x3 s2x
      ·rcases step53 k (53) with s3x|s3x
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 26 ζ N ut av yn cm I ie high.eq high.w2 g y t l s0x2 s0x3 s1x s2x s3x
       ·rcases splitGap53 R (by decide) (21) with s4x|s4x
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 27 ζ N F A B av yn cm I high.w2 g y t l s0x2 s0x3 s1x s3x s4x
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 28 ζ N F B ut av yn cm I high.eq high.w2 g y t l s0x2 s0x3 s1x s4x
     ·have s1x6:1≤e:=by have:=S;omega
      rcases splitGap53 R (by decide) (21) with s2x|s2x
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 29 ζ lev N F A ut av yn cm I high.w2 g y t l s0x2 s0x3 s1x s2x
      ·rcases step53 k (56) with s3x|s3x
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 30 ζ S N ut ay cm I high.eq high.w2 g y t l s0x3 s1x s1x1 s1x5 s2x s3x
       ·rcases splitGap53 R (by decide) (22) with s4x|s4x
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 31 ζ S N A ut av yn cm I high.eq high.w2 g y t l s0x2 s0x3 s3x s4x
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 0 ζ S N A ut ay cm I high.eq high.w2 g y t l s0x3 s1x s1x1 s1x5 s4x
    ·rcases V with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 1 ζ lev N A ut av yn cm I high.eq high.w2 lm g y t l s0x1 s0x3 s1x
     ·have s1x6:1≤e:=by have:=S;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 2 ζ lev S N A ut ay cm I high.eq high.w2 g y t l s0x3 s1x s1x1 s1x5
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 3 ζ lev N F A ut uv av yn cm I high.w2 high.w5 lm g y t l s0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 3 ζ lev N F A ut uv av yn cm I high.w2 high.w5 lm g y t l s0x3
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 4 ζ lev Q U A D B uv yn K cm J I M high.w2 lm la y7 eq7
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 5 ζ lev Q A D B uv ue yn cm J I M high.eq high.w2 lm la y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 6 ζ lev Q F h.so D B uv ue yn I M high.eq hw high.w2 la g cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 7 ζ lev Q F A D B uv ue ay I M high.eq hw high.w2 la g cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 8 ζ lev Q F A re D B uv yn cm I M high.eq hw high.w2 la cg y
