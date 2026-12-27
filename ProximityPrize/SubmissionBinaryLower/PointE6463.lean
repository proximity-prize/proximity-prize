import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 48819126 (.sub (.v 0) (.v 1))) (.mul 46734500 (.v 1))) (.mul (-44578460) (.v 2))) (.mul 18874260 (.v 3))) (.mul 18147647 (.sub (.v 4) (.v 5)))) (.mul (-36484871) (.v 6))) (.mul (-21415515) (.sub (.v 7) (.v 5)))) (.mul 1500000 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 5669098 (.v 11))) (.mul 334244 (.v 12))) (.mul 100 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr9:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr15:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr16:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr17:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr18:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr19:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr20:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr21:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr22:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr23:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr24:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr25:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def fr26:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def fr27:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr29:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr30:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def fr31:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fr32:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr33:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 4)
private noncomputable def fr34:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr35:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr36:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 8)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def fr37:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 8)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 12))
private noncomputable def fr38:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def fr39:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr40:FQ.R:=.le (.k 64) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr42:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr43:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 48819126 (.sub (.v 0) (.v 1))) (.mul 46734500 (.v 1))) (.mul (-44578460) (.v 2))) (.mul 18874260 (.v 3))) (.mul 18147647 (.sub (.v 4) (.v 5)))) (.mul (-36484871) (.v 6))) (.mul (-21415515) (.sub (.v 7) (.v 5)))) (.mul 1500000 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 5669098 (.v 11))) (.mul 50 (.v 6))) (.mul 334244 (.v 12))) (.mul 100 (.v 10))) (.mul 93800 (.v 13))) (.k 0)
private noncomputable def fr44:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr45:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fr46:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr47:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.neg (.k 1)))
private noncomputable def fr48:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr49:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr51:FQ.R:=.le (.mul 64 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr52:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr53:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr54:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr55:FQ.R:=.le (.v 5) (.v 4)
private noncomputable def fr56:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr57:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr58:FQ.R:=.le (.mul 64 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr59:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr60:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr61:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 0))
private noncomputable def fr62:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr63:FQ.R:=.le (.v 4) (.add (.v 3) (.v 0))
private noncomputable def fr64:FQ.R:=.le (.mul 64 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fr65:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr66:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def fr67:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr68:FQ.R:=.le (.v 7) (.k 3)
private noncomputable def fr69:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 7)
private noncomputable def fr70:FQ.R:=.le (.v 4) (.k 3)
private noncomputable def fr71:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 4)
private noncomputable def fr72:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def fr73:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1))
private noncomputable def fr74:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def fr75:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr76:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr77:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr78:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr79:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr80:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr81:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 64 (.k 0))
private noncomputable def fr82:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr83:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr84:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr85:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 12) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr86:FQ.R:=.le (.mul 64 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr87:FQ.R:=.le (.v 2) (.k 3)
private noncomputable def fr88:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fr89:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr90:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def fr91:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def fr92:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 2))
private noncomputable def fr93:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr94:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr95:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr96:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr97:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr98:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 64 (.k 2))
private noncomputable def fr99:FQ.R:=.le (.v 4) (.k 50)
private noncomputable def fr100:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr101:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr102:FQ.R:=.le (.k 64) (.v 8)
private noncomputable def fr103:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 7)) (.v 0))
private noncomputable def fr104:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr105:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 64 (.k 2))
private noncomputable def fr106:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 25))
private noncomputable def fr107:FQ.R:=.le (.sub (.v 13) (.k 64)) (.v 11)
private noncomputable def fr108:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 13)) (.v 8)) (.v 4))
private noncomputable def fr109:FQ.R:=.le (.v 7) (.k 77)
private noncomputable def fr110:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr111:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr112:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 1))
private noncomputable def fr113:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 4)
private noncomputable def fr114:FQ.R:=.le (.mul 64 (.add (.k 1) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr115:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr116:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 4)
private noncomputable def fr117:FQ.R:=.le (.v 3) (.k 37)
private noncomputable def fr118:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 64 (.k 2))
private noncomputable def fr119:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 3)
private noncomputable def fr120:FQ.R:=.le (.add (.k 37) (.k 1)) (.v 0)
private noncomputable def fr121:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 25))
private noncomputable def fr122:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 2))
private noncomputable def fr123:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr124:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr125:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr126:FQ.R:=.eq (.v 13) (.k 64)
private noncomputable def fr127:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 12)
private noncomputable def fr128:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr129:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr130:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr131:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr132:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr133:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr134:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def fr135:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr136:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr137:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr138:FQ.R:=.le (.v 5) (.sub (.add (.mul 2 (.v 3)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr139:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr140:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr141:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr142:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 21))
private noncomputable def fr143:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr144:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fr145:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr146:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr147:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr148:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def fr149:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 9)) (.v 6)) (.v 3))
private noncomputable def fr150:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr151:FQ.R:=.eq (.v 9) (.k 64)
private noncomputable def fr152:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr153:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr154:FQ.R:=.le (.v 8) (.k 147)
private noncomputable def fr155:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 1))
private noncomputable def fr156:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def fr157:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 8)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr158:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def fr159:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 7))
private noncomputable def fr160:FQ.R:=.le (.v 7) (.k 147)
private noncomputable def fr161:FQ.R:=.le (.v 6) (.k 4)
private noncomputable def fr162:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr163:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr164:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr165:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr166:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 5)
private noncomputable def fr167:FQ.R:=.le (.v 2) (.k 45)
private noncomputable def fr168:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr169:FQ.R:=.le (.add (.k 45) (.k 1)) (.v 0)
private noncomputable def fr170:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 22))
private noncomputable def fr171:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr172:FQ.R:=.le (.v 8) (.k 121)
private noncomputable def fr173:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 3))
private noncomputable def fr174:FQ.R:=.le (.v 7) (.k 121)
private noncomputable def fr175:FQ.R:=.le (.v 2) (.k 54)
private noncomputable def fr176:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 3)
private noncomputable def fr177:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr179:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 3))
private noncomputable def fr180:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def fr181:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def fr182:FQ.R:=.le (.add (.k 121) (.k 1)) (.v 12)
private noncomputable def fr183:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr184:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr185:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def fr186:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr187:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 2)
private noncomputable def fr188:FQ.R:=.le (.v 7) (.k 154)
private noncomputable def fr189:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def fr190:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr191:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr192:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr193:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def fr194:FQ.R:=.le (.v 8) (.k 4)
private noncomputable def fr195:FQ.R:=.le (.add (.k 154) (.k 1)) (.v 12)
private noncomputable def fr196:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr197:FQ.R:=.le (.add (.k 147) (.k 1)) (.v 12)
private noncomputable def fr198:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr199:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr200:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr201:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 12)
private noncomputable def fr202:FQ.R:=.eq (.v 13) (.mul 2 (.k 64))
private noncomputable def fr203:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def fr204:FQ.R:=.eq (.v 5) (.mul 3 (.k 64))
private noncomputable def fr205:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 63))
private noncomputable def fr206:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr207:FQ.R:=.eq (.v 13) (.mul 3 (.k 64))
private noncomputable def fr208:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 11))
private noncomputable def fr209:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 7))
private noncomputable def fr210:FQ.R:=.le (.v 7) (.k 256)
private noncomputable def fr211:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr212:FQ.R:=.le (.mul 64 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr213:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def fr214:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr215:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr216:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr217:FQ.R:=.eq (.v 7) (.mul 3 (.k 64))
private noncomputable def fr218:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 4)
private noncomputable def fr219:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr220:FQ.R:=.le (.v 3) (.k 128)
private noncomputable def fr221:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 7)
private noncomputable def fr222:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr223:FQ.R:=.le (.v 7) (.k 257)
private noncomputable def fr224:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 4)
private noncomputable def fr225:FQ.R:=.le (.v 3) (.k 127)
private noncomputable def fr226:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr227:FQ.R:=.eq (.v 6) (.mul 3 (.k 64))
private noncomputable def fr228:FQ.R:=.le (.v 2) (.k 129)
private noncomputable def fr229:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 0)
private noncomputable def fr230:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 64))
private noncomputable def fr231:FQ.R:=.le (.mul 2 (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr232:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 2))
private noncomputable def fr233:FQ.R:=.le (.mul 5 (.v 3)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr234:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 3)
private noncomputable def fr235:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 64))
private noncomputable def fr236:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr237:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
private noncomputable def fr238:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 64))
private noncomputable def fr239:FQ.R:=.le (.v 7) (.k 258)
private noncomputable def fr240:FQ.R:=.le (.add (.k 258) (.k 1)) (.v 7)
private noncomputable def fr241:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr242:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr243:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr244:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr245:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr246:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr247:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr248:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr249:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 64))
private noncomputable def fr250:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 32504625 (.sub (.v 0) (.v 1))) (.mul 30918210 (.v 1))) (.mul (-29340872) (.v 2))) (.mul 11730924 (.v 3))) (.mul 12382566 (.sub (.v 4) (.v 5)))) (.mul (-24112891) (.v 6))) (.mul (-14303552) (.sub (.v 7) (.v 5)))) (.mul 960668 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 4494213 (.v 11))) (.mul 283687 (.v 12))) (.mul 100 (.v 10))) (.k 0)
private noncomputable def fr251:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr252:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr253:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 32504625 (.sub (.v 0) (.v 1))) (.mul 30918210 (.v 1))) (.mul (-29340872) (.v 2))) (.mul 11730924 (.v 3))) (.mul 12382566 (.sub (.v 4) (.v 5)))) (.mul (-24112891) (.v 6))) (.mul (-14303552) (.sub (.v 7) (.v 5)))) (.mul 960668 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 4494213 (.v 11))) (.mul 30049828 (.v 6))) (.mul 283687 (.v 12))) (.mul 100 (.v 10))) (.mul 50 (.v 13))) (.k 0)
private noncomputable def fr254:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr255:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr256:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 21))
private noncomputable def fr257:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr258:FQ.R:=.le (.v 2) (.k 52)
private noncomputable def fr259:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr260:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def fr261:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 5))
private noncomputable def fr262:FQ.R:=.le (.mul 4 (.add (.k 5) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr263:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr264:FQ.R:=.eq (.v 5) (.mul 2 (.k 64))
private noncomputable def fr265:FQ.R:=.le (.mul 4 (.k 64)) (.v 5)
private noncomputable def fr266:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 2)
private noncomputable def fr267:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def fr268:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr269:FQ.R:=.le (.v 1) (.k 53)
private noncomputable def fr270:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr271:FQ.R:=.le (.add (.k 37) (.k 1)) (.v 3)
private noncomputable def fr272:FQ.R:=.le (.v 3) (.k 38)
private noncomputable def fr273:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 3)
private noncomputable def fr274:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr275:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr276:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr277:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 9)) (.v 5)) (.v 1))
private noncomputable def fr278:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 4)))
private noncomputable def fr279:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 0)) (.mul 4 (.v 4))) (.v 5)) (.v 3))) (.mul 18 (.v 7))) (.mul 10 (.v 2))) (.v 8)
private noncomputable def fr280:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 1))
private noncomputable def fr281:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 2))) (.mul 4 (.k 5))
private noncomputable def fr282:FQ.R:=.le (.v 8) (.k 53)
private noncomputable def fr283:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 1)
private noncomputable def fr284:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr285:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def fr286:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr287:FQ.R:=.le (.v 10) (.k 20)
private noncomputable def fr288:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 1)
private noncomputable def fr289:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 5))
private noncomputable def fr290:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fr291:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 4))
private noncomputable def fr292:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr293:FQ.R:=.le (.mul 4 (.add (.k 4) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr294:FQ.R:=.le (.v 12) (.k 47)
private noncomputable def fr295:FQ.R:=.le (.v 8) (.k 6)
private noncomputable def fr296:FQ.R:=.le (.add (.k 6) (.k 1)) (.v 8)
private noncomputable def fr297:FQ.R:=.le (.v 7) (.k 88)
private noncomputable def fr298:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 7)
private noncomputable def fr299:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 10)
private noncomputable def fr300:FQ.R:=.le (.v 7) (.k 151)
private noncomputable def fr301:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 22))
private noncomputable def fr302:FQ.R:=.le (.v 7) (.k 87)
private noncomputable def fr303:FQ.R:=.le (.v 12) (.k 154)
private noncomputable def fr304:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr305:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr306:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fr307:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 4)
private noncomputable def fr308:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr309:FQ.R:=.le (.v 2) (.k 46)
private noncomputable def fr310:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 4)
private noncomputable def fr311:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 4)) (.v 1))
private noncomputable def fr312:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr313:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 23))
private noncomputable def fr314:FQ.R:=.le (.mul 2 (.add (.k 23) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr315:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 6))
private noncomputable def fr316:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr317:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr318:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr319:FQ.R:=.le (.v 2) (.k 50)
private noncomputable def fr320:FQ.R:=.le (.v 8) (.k 14)
private noncomputable def fr321:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr322:FQ.R:=.le (.v 12) (.k 69)
private noncomputable def fr323:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 8)
private noncomputable def fr324:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 12)
private noncomputable def fr325:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 8))
private noncomputable def fr326:FQ.R:=.le (.mul 2 (.add (.k 8) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr327:FQ.R:=.le (.v 7) (.k 93)
private noncomputable def fr328:FQ.R:=.le (.add (.k 93) (.k 1)) (.v 7)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr50,fr243],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr168,fr169,fr170],[1,1,1]⟩,⟨[fr168,fr229,fr230],[1,1,1]⟩,⟨[fr288,fr50,fr289],[1,2,1]⟩,⟨[fr290,fr288,fr291],[2,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr23,fr145,fr198,fr52],[3,1,1,2]⟩,⟨[fr2,fr145,fr198,fr46],[2,1,1,3]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr23,fr80,fr81,fr60,fr27],[2,1,1,3,2]⟩,⟨[fr23,fr118,fr119,fr120,fr121],[2,1,2,2,2]⟩,⟨[fr67,fr4,fr46,fr199,fr200],[3,2,1,1,2]⟩,⟨[fr2,fr145,fr165,fr308,fr309],[2,1,1,3,3]⟩]
private theorem frk3:FQ.allOk 4 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr23,fr24,fr25,fr26,fr27],[1,2,2,1,1]⟩,⟨[fr28,fr62,fr63,fr46,fr64],[2,2,2,2,1]⟩,⟨[fr28,fr62,fr63,fr66,fr64],[2,2,2,2,1]⟩,⟨[fr62,fr63,fr66,fr82,fr64],[2,2,2,(-2),1]⟩,⟨[fr62,fr63,fr87,fr82,fr64],[2,2,2,(-2),1]⟩,⟨[fr3,fr53,fr28,fr115,fr116,fr117],[7,3,1,1,1,2]⟩,⟨[fr3,fr28,fr115,fr218,fr220,fr50],[4,1,1,1,2,3]⟩,⟨[fr3,fr53,fr28,fr115,fr224,fr225],[7,3,1,1,1,2]⟩]
private theorem frk4:FQ.allOk 5 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr67,fr28,fr62,fr128,fr129,fr130,fr131],[5,3,3,3,4,1,6]⟩,⟨[fr67,fr28,fr62,fr128,fr130,fr204,fr205],[5,3,3,3,1,(-4),6]⟩,⟨[fr67,fr2,fr245,fr82,fr246,fr247],[2,1,1,(-3),1,1]⟩,⟨[fr214,fr245,fr82,fr246,fr248],[1,1,(-5),1,1]⟩,⟨[fr28,fr62,fr128,fr129,fr214,fr130,fr255],[3,2,3,4,1,1,6]⟩,⟨[fr67,fr28,fr62,fr128,fr130,fr263,fr264],[5,3,3,3,1,6,(-4)]⟩,⟨[fr67,fr28,fr62,fr128,fr130,fr263,fr204],[5,3,3,3,1,6,(-4)]⟩,⟨[fr67,fr28,fr62,fr128,fr130,fr263,fr265],[5,3,3,3,1,6,4]⟩,⟨[fr28,fr129,fr214,fr130,fr191,fr275,fr193],[3,4,3,1,2,3,8]⟩,⟨[fr67,fr305,fr306,fr145,fr165,fr301,fr307],[19,2,8,5,5,8,10]⟩]
private theorem frk5:FQ.allOk 6 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr3,fr53,fr28,fr54,fr55,fr56,fr57,fr58],[14,4,2,2,2,2,6,1]⟩,⟨[fr162,fr163,fr164,fr145,fr165,fr50,fr166,fr167],[18,(-15),3,2,2,11,15,27]⟩,⟨[fr189,fr162,fr190,fr145,fr165,fr191,fr192,fr193],[6,8,2,3,3,7,6,19]⟩,⟨[fr28,fr62,fr214,fr226,fr163,fr227,fr224,fr228],[3,2,1,1,3,2,3,3]⟩,⟨[fr23,fr189,fr232,fr233,fr234,fr235,fr236,fr50],[7,3,1,1,5,10,3,8]⟩,⟨[fr67,fr62,fr163,fr245,fr82,fr246,fr227,fr249],[3,1,(-1),1,(-5),(-1),(-2),3]⟩,⟨[fr226,fr163,fr263,fr266,fr267,fr268,fr50,fr269],[2,6,2,2,3,4,6,6]⟩,⟨[fr28,fr62,fr162,fr214,fr226,fr163,fr263,fr248],[6,4,2,2,2,3,3,3]⟩,⟨[fr67,fr62,fr162,fr163,fr245,fr263,fr82,fr246],[3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[fr28,fr189,fr162,fr214,fr190,fr191,fr192,fr193],[3,3,4,3,1,2,3,8]⟩,⟨[fr28,fr62,fr257,fr284,fr268,fr139,fr285,fr258],[10,6,4,2,8,5,2,10]⟩,⟨[fr28,fr62,fr257,fr284,fr268,fr139,fr171,fr143],[10,4,6,2,8,5,2,10]⟩,⟨[fr186,fr284,fr153,fr268,fr139,fr145,fr141,fr143],[9,2,2,8,5,5,5,10]⟩,⟨[fr67,fr162,fr163,fr164,fr145,fr165,fr301,fr166],[29,12,(-10),2,5,5,18,10]⟩,⟨[fr23,fr189,fr162,fr311,fr233,fr312,fr313,fr50],[7,5,6,(-5),1,5,9,5]⟩,⟨[fr186,fr284,fr268,fr139,fr145,fr141,fr314,fr175],[9,2,8,5,5,5,2,10]⟩]
private theorem frk6:FQ.allOk 7 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr3,fr53,fr94,fr28,fr95,fr96,fr97,fr98,fr99],[7,3,3,1,1,6,(-3),1,5]⟩,⟨[fr136,fr137,fr138,fr139,fr140,fr141,fr50,fr142,fr143],[13,39,1,20,26,4,32,1,40]⟩,⟨[fr28,fr62,fr213,fr214,fr215,fr216,fr217,fr218,fr219],[3,2,3,1,1,6,8,6,3]⟩,⟨[fr28,fr62,fr257,fr136,fr137,fr139,fr140,fr258],[6,4,2,2,6,3,4,6]⟩,⟨[fr67,fr316,fr96,fr216,fr317,fr145,fr165,fr318,fr319],[11,10,12,(-10),2,5,5,10,18]⟩]
private theorem frk7:FQ.allOk 8 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr100,fr3,fr101,fr28,fr102,fr103,fr104,fr105,fr50,fr106],[4,4,2,2,6,1,(-3),1,4,5]⟩,⟨[fr156,fr157,fr145,fr139,fr158,fr159,fr50,fr153,fr160,fr161],[120,60,140,140,480,7,314,160,14,190]⟩,⟨[fr156,fr157,fr145,fr139,fr158,fr141,fr159,fr50,fr174,fr175],[(-30),120,100,255,420,40,3,526,6,390]⟩,⟨[fr180,fr156,fr157,fr145,fr139,fr158,fr141,fr50,fr181,fr175],[6,(-6),12,8,27,36,8,44,6,54]⟩,⟨[fr180,fr184,fr157,fr145,fr139,fr158,fr141,fr50,fr185,fr143],[9,3,18,13,45,60,13,73,9,90]⟩,⟨[fr186,fr156,fr145,fr158,fr159,fr50,fr153,fr187,fr161,fr188],[20,20,20,40,1,2,20,40,30,2]⟩,⟨[fr100,fr3,fr53,fr101,fr28,fr54,fr102,fr104,fr256,fr105],[5,7,3,3,1,1,6,(-3),5,1]⟩,⟨[fr100,fr3,fr101,fr28,fr102,fr103,fr104,fr105,fr106,fr50],[4,4,2,2,6,1,(-3),1,5,4]⟩,⟨[fr28,fr148,fr257,fr184,fr156,fr153,fr158,fr139,fr155,fr143],[3,1,3,1,4,2,4,2,1,4]⟩,⟨[fr186,fr156,fr153,fr158,fr145,fr141,fr159,fr187,fr300,fr161],[23,20,20,40,21,1,1,40,2,30]⟩]
private theorem frk8:FQ.allOk 9 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr148,fr149,fr150,fr145,fr139,fr151,fr141,fr152,fr153,fr154,fr155],[1460,1170,114,894,580,2796,314,29,1874,58,1460]⟩,⟨[fr148,fr149,fr150,fr145,fr139,fr151,fr152,fr50,fr171,fr172,fr173],[190,120,60,140,140,480,7,314,160,14,190]⟩,⟨[fr276,fr23,fr213,fr277,fr151,fr278,fr279,fr280,fr281,fr282,fr283],[5,26,55,60,120,20,1,55,18,1,100]⟩]
private theorem frk9:FQ.allOk 10 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[1,5669098,6713243,29465354,1816108,268518,334244,267868,325,1499675,36484871,1499675,(-18337224),3000100]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr14,fr7,fr8,fr10,fr12,fr15],[1,5669098,9712593,29465354,1816108,268518,334244,3000100,267868,1500000,36484871,(-18337224),2999350]⟩,⟨[fr0,fr1,fr3,fr5,fr6,fr14,fr7,fr9,fr16,fr10,fr17,fr18,fr19,fr20],[1,5669098,103902212,2084626,334244,3000100,267868,1500000,18337224,44697464,16205008,1500000,28366575,26549817]⟩,⟨[fr0,fr1,fr21,fr2,fr3,fr5,fr6,fr14,fr7,fr9,fr10,fr12,fr18,fr22],[1,5669098,2132216,10029351,28831838,2084626,334244,3000100,267868,1500000,32535897,(-16205008),1500000,1816758]⟩,⟨[fr0,fr1,fr2,fr28,fr5,fr6,fr14,fr7,fr9,fr11,fr12,fr29,fr30,fr22],[1,5669098,4673421,9059989,11144615,334244,3000100,267868,1500000,5355930,7270900,3855930,25608124,36484871]⟩,⟨[fr0,fr1,fr2,fr4,fr5,fr6,fr14,fr7,fr9,fr16,fr12,fr31,fr32,fr33],[8,45352784,633380612,489830,16187178,2673952,24000800,2142944,273756666,291878968,(-118619724),136878333,261756666,400679233]⟩,⟨[fr0,fr1,fr21,fr3,fr28,fr5,fr6,fr14,fr7,fr34,fr11,fr12,fr29,fr35],[1,5669098,36484871,12406652,12161652,14246278,334244,3000100,267868,5489205,3040146,18147647,8529351,6989205]⟩,⟨[fr0,fr1,fr2,fr4,fr5,fr6,fr14,fr7,fr9,fr16,fr11,fr12,fr32,fr33],[8,45352784,359623946,489830,16187178,2673952,24000800,2142944,136878333,291878968,136878333,(-118619724),124878333,263800900]⟩,⟨[fr0,fr1,fr21,fr2,fr3,fr28,fr5,fr6,fr14,fr7,fr10,fr12,fr35],[1,5669098,5998700,8529351,29465354,1183242,3267868,334244,3000100,267868,30486171,(-12338524),1500000]⟩,⟨[fr0,fr1,fr3,fr4,fr6,fr14,fr7,fr9,fr10,fr11,fr29,fr31,fr36,fr30],[174,986423052,4827286648,362724924,35599172,522017400,46609032,261000000,6291969344,683044346,3735306920,1205445607,11279642,1477647479]⟩,⟨[fr0,fr1,fr2,fr28,fr5,fr14,fr7,fr9,fr16,fr11,fr12,fr36,fr32,fr33],[8,45352784,377494464,1181390,17858398,24000800,2142944,201220303,285194088,94262223,(-168756324),1336976,189220303,367416540]⟩,⟨[fr0,fr1,fr21,fr3,fr28,fr5,fr14,fr7,fr9,fr16,fr10,fr12,fr29,fr37],[1,5669098,673317,37811227,1525682,3610308,3000100,267868,1500000,2003433,32972511,(-8139984),10198540,167122]⟩,⟨[fr0,fr1,fr3,fr4,fr5,fr14,fr38,fr7,fr9,fr16,fr10,fr11,fr39,fr40],[1,5669098,24476807,1148270,936356,3000100,334244,267868,1500000,6991411,29159216,1834244,8663931,9837750]⟩,⟨[fr0,fr1,fr21,fr3,fr28,fr5,fr6,fr14,fr7,fr8,fr16,fr41,fr42],[2,11338196,69704330,21547892,22690598,26859850,668488,6000200,535736,3000000,3265412,20324114,18147647]⟩,⟨[fr250,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr251,fr10,fr11,fr12,fr13],[4,17976852,19536134,75544432,6344462,1198,1134748,949,3841723,700,96450864,3841723,(-46921300),7685744]⟩,⟨[fr250,fr1,fr2,fr3,fr4,fr5,fr6,fr14,fr59,fr8,fr10,fr12,fr15],[2,8988426,13609440,37772216,3172231,599,567374,3842522,350,1921336,48225782,(-23460650),3841373]⟩,⟨[fr250,fr1,fr3,fr5,fr6,fr14,fr59,fr9,fr16,fr10,fr17,fr18,fr19,fr20],[1,4494213,67686523,1586415,283687,1921261,175,960668,11730325,29956943,9518762,960668,19161142,17574377]⟩,⟨[fr250,fr1,fr21,fr2,fr3,fr5,fr6,fr14,fr59,fr9,fr10,fr12,fr18,fr22],[1,4494213,2211563,7430817,17633914,1586415,283687,1921261,175,960668,20314563,(-9518762),960668,1586765]⟩,⟨[fr250,fr1,fr2,fr28,fr5,fr6,fr14,fr59,fr9,fr16,fr11,fr12,fr22,fr32],[12,53930556,195000484,39645962,58682942,3404244,23055132,2100,68182443,117358696,68182443,(-23405204),171995996,56654427]⟩,⟨[fr250,fr1,fr21,fr2,fr3,fr28,fr5,fr6,fr14,fr59,fr12,fr22,fr35],[3,13482639,52067155,19410447,16115288,21275231,26034476,851061,5763783,525,16876180,20271518,2882004]⟩,⟨[fr250,fr1,fr2,fr5,fr6,fr14,fr59,fr9,fr16,fr10,fr11,fr12,fr22,fr32],[4,17976852,38569520,6345660,1134748,7685044,700,22727481,12688924,39645962,22727481,(-34232376),44116678,18884809]⟩,⟨[fr250,fr1,fr21,fr2,fr3,fr28,fr5,fr6,fr14,fr59,fr10,fr12,fr35],[1,4494213,3841373,6470149,18886108,334571,1920986,283687,1921261,175,20271518,(-7888952),960668]⟩,⟨[fr250,fr1,fr3,fr4,fr6,fr14,fr59,fr9,fr10,fr11,fr29,fr31,fr36,fr30],[87,390996531,1594152320,138018105,14913799,167149707,15225,83578116,2073404092,205686904,1215929788,351571100,4883485,449210350]⟩,⟨[fr250,fr1,fr2,fr4,fr5,fr14,fr59,fr9,fr16,fr11,fr12,fr36,fr32,fr33],[16,71907408,517198242,1633846,23748794,30740176,2800,286127417,374458776,104567737,(-230977036),2269496,270756729,519877932]⟩,⟨[fr250,fr1,fr3,fr28,fr5,fr6,fr14,fr59,fr9,fr16,fr10,fr12,fr29,fr37],[47,211228011,1223835669,54799045,129360550,395589,90299267,8225,45151396,116508801,984452826,(-143718224),407668104,6468850]⟩,⟨[fr250,fr1,fr3,fr4,fr5,fr14,fr38,fr59,fr9,fr16,fr10,fr11,fr39,fr40],[1,4494213,13837849,1019391,567024,1921261,283687,175,960668,6747783,17081421,1244355,8167517,6433186]⟩,⟨[fr250,fr1,fr21,fr3,fr44,fr28,fr5,fr6,fr14,fr252,fr8,fr41,fr42],[1,4494213,24112891,4223668,860721,6804720,8391135,283687,1921436,350,960668,6470149,6191283]⟩]
private theorem frk10:FQ.allOk 13 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr43,fr1,fr21,fr2,fr44,fr28,fr5,fr6,fr14,fr7,fr8,fr45,fr46,fr47],[2,11338196,72969642,17058702,60972342,2366484,6535736,668488,6000200,535736,3000000,187600,63013976,18147647]⟩,⟨[fr43,fr1,fr3,fr28,fr5,fr6,fr14,fr7,fr48,fr8,fr45,fr49,fr50,fr51],[1,5669098,114432296,37668063,39752689,334244,3000100,36752689,36484821,1500000,93800,78968292,106923762,9168587]⟩,⟨[fr43,fr1,fr21,fr44,fr28,fr5,fr6,fr14,fr7,fr8,fr45,fr46,fr52,fr47],[2,11338196,72969642,60972342,2366484,6535736,668488,6000200,535736,3000000,187600,63013976,17058702,18147647]⟩,⟨[fr43,fr1,fr21,fr4,fr6,fr7,fr59,fr8,fr45,fr46,fr52,fr60,fr20,fr61],[2,11338196,79505378,4169252,668488,12536136,6000200,3000000,187600,89156920,93469000,80579550,6535736,21415515]⟩,⟨[fr43,fr1,fr21,fr3,fr53,fr28,fr5,fr6,fr7,fr59,fr8,fr45,fr49,fr22],[1,5669098,18337174,56511019,15427419,19330889,21415515,334244,6268068,3000100,1500000,93800,23956770,18147647]⟩,⟨[fr43,fr1,fr21,fr2,fr4,fr6,fr7,fr59,fr8,fr45,fr46,fr65,fr20,fr61],[2,11338196,79505378,93469000,4169252,668488,12536136,6000200,3000000,187600,89156920,80579550,6535736,21415515]⟩,⟨[fr43,fr1,fr21,fr3,fr28,fr5,fr6,fr7,fr59,fr8,fr45,fr22,fr67,fr50],[1,5669098,18337174,41083600,19330889,21415515,334244,6268068,3000100,1500000,93800,18147647,23956770,15427419]⟩,⟨[fr43,fr1,fr21,fr4,fr6,fr7,fr59,fr8,fr45,fr46,fr65,fr22,fr68,fr52],[1,5669098,18337174,2084626,334244,6268068,3000100,1500000,93800,44578460,18874260,18147647,21415515,46734500]⟩,⟨[fr43,fr1,fr21,fr5,fr6,fr7,fr59,fr8,fr45,fr39,fr46,fr65,fr69,fr70],[1,5669098,36484821,2084626,334244,6268068,3000100,1500000,93800,42565248,36239956,14705008,23234359,24417601]⟩,⟨[fr43,fr1,fr21,fr3,fr28,fr5,fr6,fr7,fr59,fr8,fr45,fr39,fr67,fr71],[2,11338196,72969642,20457524,23234359,27403611,668488,12536136,6000200,3000000,187600,15427419,17058702,20867875]⟩,⟨[fr43,fr1,fr21,fr2,fr4,fr6,fr7,fr59,fr8,fr45,fr46,fr72,fr73,fr61],[2,11338196,79505378,93469000,4169252,668488,12536136,6000200,3000000,187600,89156920,80579550,6535736,21415515]⟩,⟨[fr43,fr1,fr21,fr3,fr28,fr5,fr6,fr14,fr7,fr8,fr45,fr39,fr74,fr75],[2,11338196,52101767,20457524,23234359,27403611,668488,6000200,535736,3000000,187600,15427419,17058702,20867875]⟩,⟨[fr43,fr1,fr21,fr2,fr4,fr6,fr14,fr7,fr8,fr45,fr76,fr77,fr78,fr67],[1,5669098,36484821,46734500,2084626,334244,3000100,267868,1500000,93800,44578460,18147647,21415515,23956770]⟩,⟨[fr43,fr1,fr21,fr2,fr4,fr6,fr14,fr7,fr8,fr45,fr76,fr77,fr79,fr72],[1,5669098,36484821,46734500,2084626,334244,3000100,267868,1500000,93800,44578460,18147647,21415515,18874260]⟩,⟨[fr43,fr1,fr21,fr53,fr28,fr5,fr6,fr14,fr7,fr8,fr45,fr74,fr76,fr22],[1,5669098,18337174,15427419,19330889,21415515,334244,3000100,267868,1500000,93800,23956770,(-56511019),18147647]⟩,⟨[fr43,fr1,fr21,fr2,fr53,fr4,fr6,fr14,fr7,fr8,fr45,fr83,fr20,fr61],[2,11338196,79505378,182625920,89156920,4169252,668488,6000200,535736,3000000,187600,80579550,6535736,21415515]⟩,⟨[fr43,fr1,fr21,fr2,fr53,fr4,fr14,fr84,fr8,fr9,fr85,fr45,fr39,fr20,fr86],[3,17007294,139312707,80137987,132666272,6253878,978444,1069108,3430892,1069108,334244,281400,140923965,29858244,34996270]⟩,⟨[fr43,fr1,fr21,fr2,fr28,fr5,fr6,fr14,fr7,fr8,fr45,fr39,fr83,fr46],[1,5669098,36484821,20867875,1183242,3267868,334244,3000100,267868,1500000,93800,18147647,12338524,31506988]⟩,⟨[fr43,fr1,fr21,fr2,fr4,fr6,fr14,fr7,fr8,fr45,fr83,fr76,fr78,fr61],[2,11338196,72969642,93469000,4169252,668488,6000200,535736,3000000,187600,60972342,89156920,6535736,18147647]⟩,⟨[fr43,fr1,fr21,fr2,fr53,fr4,fr14,fr38,fr7,fr84,fr8,fr45,fr88,fr73,fr61],[2,11338196,81510842,161234304,88488432,4169252,6000200,668488,2541200,668488,3000000,187600,88601406,9209688,22752491]⟩,⟨[fr43,fr1,fr21,fr2,fr4,fr14,fr84,fr8,fr9,fr85,fr45,fr89,fr39,fr73,fr86],[3,17007294,271978979,80137987,6253878,978444,1069108,3430892,1069108,334244,281400,132666272,140923965,29858244,34996270]⟩,⟨[fr43,fr1,fr21,fr2,fr28,fr5,fr6,fr14,fr7,fr8,fr45,fr39,fr88,fr46],[1,5669098,36484821,20867875,1183242,3267868,334244,3000100,267868,1500000,93800,18147647,12338524,31506988]⟩,⟨[fr43,fr1,fr21,fr2,fr4,fr6,fr14,fr7,fr8,fr45,fr75,fr90,fr76,fr78],[1,5669098,18337174,46734500,2084626,334244,3000100,267868,1500000,93800,18147647,23956770,44578460,21415515]⟩,⟨[fr43,fr1,fr21,fr2,fr53,fr4,fr6,fr14,fr7,fr8,fr45,fr39,fr91,fr92],[1,5669098,39752689,69897445,44578460,2084626,334244,3000100,267868,1500000,93800,21415515,18874260,3267868]⟩,⟨[fr43,fr1,fr21,fr2,fr53,fr28,fr5,fr6,fr14,fr7,fr8,fr45,fr39,fr93],[1,5669098,30315559,15359291,6829940,7352504,9437130,334244,3000100,267868,1500000,93800,11978385,6169262]⟩,⟨[fr43,fr21,fr2,fr28,fr5,fr6,fr14,fr7,fr9,fr107,fr45,fr108,fr46,fr109,fr110],[1,16837174,20507736,7352504,9437130,334244,3000100,267868,1500000,5669098,2762898,1500000,6829940,10478385,19647647]⟩,⟨[fr43,fr21,fr3,fr53,fr28,fr5,fr6,fr14,fr7,fr8,fr107,fr45,fr111,fr108,fr112],[5,151937934,104680015,18325587,97374723,46825511,1671220,15000500,1339340,7500000,28345490,89786832,30486171,(-30486171),30126032]⟩,⟨[fr43,fr21,fr4,fr6,fr7,fr59,fr8,fr107,fr45,fr46,fr113,fr109,fr52,fr114],[1,36484821,2084626,334244,6268068,3000100,1500000,5669098,5762898,44578460,37021907,40289775,46734500,9437130]⟩,⟨[fr43,fr21,fr2,fr3,fr28,fr5,fr6,fr14,fr7,fr9,fr107,fr45,fr108,fr122,fr110],[1,23822764,10029351,7141240,10845299,12929925,334244,3000100,267868,1500000,5669098,2762898,1500000,3492795,12662057]⟩,⟨[fr43,fr1,fr21,fr53,fr4,fr38,fr7,fr9,fr123,fr108,fr124,fr46,fr125,fr126,fr127],[27,153065646,489437044,223027071,56284902,4524438,52233936,40500000,346062311,1105712121,61282812,980591349,362903262,1069773646,4500150]⟩,⟨[fr43,fr1,fr4,fr14,fr7,fr8,fr123,fr108,fr46,fr125,fr126,fr132,fr133,fr134,fr135],[14,79367372,29184764,42001400,3750152,21000000,65911740,439388735,444958418,178913980,613817310,39116413,179140022,2339708,125712123]⟩,⟨[fr43,fr1,fr21,fr2,fr14,fr7,fr8,fr123,fr108,fr46,fr126,fr144,fr145,fr146,fr147],[1,5669098,44312724,22055707,3000100,267868,1500000,8809725,24757955,47920900,14183210,167122,2084626,9952748,25559140]⟩]
private theorem frk11:FQ.allOk 14 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr43,fr1,fr21,fr2,fr14,fr7,fr9,fr108,fr124,fr46,fr125,fr126,fr144,fr145,fr176],[2,11338196,58528410,27442284,6000200,535736,3000000,(-342440),13905496,95841800,9834565,54749504,334244,4169252,31449150]⟩,⟨[fr43,fr1,fr2,fr14,fr7,fr9,fr108,fr46,fr125,fr126,fr177,fr144,fr145,fr178,fr179],[3,17007294,247163008,9000300,803604,155964945,150951285,194616881,38338710,301621170,50854181,501366,6253878,282071646,151464945]⟩,⟨[fr43,fr1,fr21,fr2,fr14,fr7,fr9,fr108,fr124,fr46,fr126,fr144,fr145,fr182,fr176],[34,192749332,1073659490,863835254,102003400,9107512,51000000,13847650,157716912,1589972340,655373748,3715235,70877284,3933826,790334240]⟩,⟨[fr43,fr1,fr2,fr14,fr7,fr9,fr108,fr46,fr125,fr126,fr177,fr144,fr145,fr183,fr32],[3,17007294,247163008,9000300,803604,155964945,150951285,194616881,38338710,301621170,50854181,501366,6253878,282071646,151464945]⟩,⟨[fr43,fr1,fr21,fr2,fr14,fr7,fr108,fr46,fr126,fr145,fr35,fr147,fr194,fr195,fr196],[1,5669098,36484821,48819126,3000100,267868,21415515,44578460,42737230,2084626,1500000,18874260,21415515,334244,39563162]⟩,⟨[fr43,fr1,fr21,fr2,fr14,fr7,fr9,fr108,fr124,fr46,fr125,fr126,fr145,fr197,fr178],[1,5669098,13478824,10029351,3000100,267868,1500000,1500000,7757955,44578460,9437130,33938020,2084626,334244,7490087]⟩,⟨[fr43,fr1,fr21,fr53,fr4,fr14,fr7,fr9,fr123,fr108,fr124,fr46,fr125,fr126,fr201],[3,17007294,8561680,52373457,6253878,9000300,803604,4500000,39121655,126878625,10830924,81361923,48366030,140312926,1002732]⟩,⟨[fr43,fr21,fr2,fr28,fr5,fr6,fr14,fr7,fr8,fr123,fr111,fr108,fr46,fr202,fr203],[3,85137554,7080267,31311405,19057497,1002732,9000300,803604,4500000,15063016,9253893,35935155,20489820,(-5670448),(-17007294)]⟩,⟨[fr43,fr21,fr3,fr206,fr28,fr5,fr6,fr14,fr7,fr8,fr111,fr108,fr207,fr208,fr209],[15,510790563,259063284,54976761,237147408,195453294,5013660,45001500,4018020,22500000,36481752,(-91458513),(-241015006),28345490,90378096]⟩,⟨[fr43,fr2,fr4,fr5,fr6,fr14,fr7,fr8,fr46,fr207,fr208,fr210,fr211,fr212],[3,138592242,5448249,805629,1002732,9000300,803604,4500000,130512864,(-11619596),5669098,118452438,109454463,27505761]⟩,⟨[fr43,fr21,fr3,fr53,fr28,fr5,fr6,fr7,fr59,fr9,fr108,fr207,fr208,fr221,fr209],[6,218908926,248574531,53782407,103057965,115565721,2005464,37608408,18000600,9000000,9000000,(-5239192),11338196,113958513,58942941]⟩,⟨[fr43,fr21,fr4,fr6,fr7,fr59,fr34,fr108,fr46,fr207,fr208,fr222,fr52,fr223,fr212],[3,109454463,6253878,1002732,18804204,9000300,111065721,(-111065721),133735380,(-233751038),5669098,115565721,140203500,231935046,28311390]⟩,⟨[fr43,fr21,fr3,fr53,fr28,fr5,fr6,fr7,fr59,fr9,fr108,fr207,fr208,fr220,fr231],[3,50511522,138033057,32782257,53492667,59746545,1002732,18804204,9000300,4500000,4500000,(-2619596),5669098,62870310,58942941]⟩,⟨[fr43,fr21,fr6,fr7,fr59,fr123,fr108,fr46,fr207,fr208,fr237,fr238,fr222,fr145,fr52],[3,97842552,1002732,18804204,9000300,21415515,64246545,133735380,31211434,5669098,56622780,9803604,4500000,6253878,82210833]⟩,⟨[fr43,fr21,fr4,fr6,fr7,fr59,fr123,fr108,fr46,fr207,fr208,fr237,fr238,fr222,fr200],[3,97842552,82210833,1002732,18804204,9000300,21415515,64246545,133735380,31211434,5669098,56622780,9803604,4500000,75956955]⟩,⟨[fr43,fr21,fr2,fr4,fr6,fr14,fr7,fr9,fr108,fr46,fr207,fr208,fr237,fr231,fr239],[3,50511522,140203500,6253878,1002732,9000300,803604,4500000,4500000,133735380,(-2619596),5669098,56622780,58942941,59746545]⟩,⟨[fr43,fr21,fr28,fr5,fr6,fr14,fr7,fr9,fr108,fr124,fr46,fr207,fr208,fr237,fr240],[12,319931970,72022757,97038269,4010928,36001200,3214416,18000000,18000000,58942941,146788444,225293380,22676392,32414582,152766794]⟩,⟨[fr43,fr21,fr2,fr28,fr5,fr6,fr14,fr7,fr8,fr107,fr123,fr111,fr108,fr46,fr241],[3,85137554,7080267,31311405,19057497,1002732,9000300,803604,4500000,11336846,15063016,9253893,35935155,20489820,5670448]⟩,⟨[fr43,fr21,fr2,fr28,fr5,fr6,fr14,fr7,fr8,fr107,fr45,fr108,fr76,fr242,fr122],[5,182424105,12160584,66888552,77311682,1671220,15000500,1339340,7500000,28345490,89786832,(-30486171),(-86354428),(-30486171),30126032]⟩,⟨[fr43,fr1,fr21,fr2,fr4,fr14,fr7,fr8,fr108,fr244,fr76,fr242,fr125,fr126,fr134],[1,5669098,36484821,11716522,2084626,3000100,267868,1500000,18975801,27998854,(-67416956),17304581,12779570,37857802,167122]⟩,⟨[fr43,fr21,fr2,fr28,fr5,fr6,fr14,fr7,fr8,fr108,fr244,fr76,fr242,fr202,fr203],[3,109454463,31397176,22057512,28311390,1002732,9000300,803604,4500000,5809123,30126032,(-100014308),5809123,(-5670448),(-17007294)]⟩,⟨[fr43,fr21,fr2,fr28,fr5,fr6,fr14,fr7,fr8,fr108,fr76,fr242,fr207,fr208,fr231],[3,19076367,61523208,22057512,28311390,1002732,9000300,803604,4500000,35935155,20489820,35935155,60250714,5669098,90378096]⟩,⟨[fr43,fr21,fr2,fr28,fr5,fr6,fr14,fr7,fr8,fr107,fr108,fr244,fr76,fr242,fr241],[3,109454463,31397176,22057512,28311390,1002732,9000300,803604,4500000,11336846,5809123,30126032,(-100014308),5809123,5670448]⟩,⟨[fr253,fr1,fr94,fr2,fr128,fr28,fr5,fr6,fr14,fr254,fr8,fr45,fr89,fr39],[1,4494213,57913,12348998,3944301,4279047,5865462,283687,1921436,175,960668,50,5879024,8438090]⟩,⟨[fr253,fr1,fr4,fr84,fr8,fr123,fr108,fr146,fr259,fr46,fr125,fr127,fr126,fr260,fr261],[2,8988426,3172830,2355560,1921336,20612140,62317730,35322884,21096052,56326184,11181573,567374,42186800,23793662,6369860]⟩,⟨[fr253,fr1,fr4,fr38,fr7,fr8,fr123,fr108,fr146,fr259,fr46,fr125,fr126,fr260,fr262],[3,13482639,4759245,851061,11527566,2882004,22123913,67222800,40785785,33320705,88022616,10453950,45949798,21093360,5764308]⟩,⟨[fr253,fr1,fr4,fr14,fr59,fr8,fr108,fr146,fr259,fr46,fr125,fr132,fr133,fr134,fr126],[2,8988426,3172830,3842522,350,1921336,33126651,56466442,77240511,33720961,17404664,5328998,24960783,283687,66253202]⟩,⟨[fr253,fr1,fr21,fr2,fr14,fr59,fr8,fr123,fr108,fr146,fr46,fr144,fr126,fr145,fr147],[6,26965278,6871460,81972486,11527566,1050,5764008,37117714,102842532,45568356,193066452,851061,57213908,9518490,104427984]⟩,⟨[fr253,fr1,fr3,fr53,fr28,fr5,fr6,fr7,fr59,fr8,fr45,fr89,fr111,fr108,fr117],[1,4494213,137339895,41616792,37482269,14303552,283687,3842522,1921436,960668,24765182,18319503,12382566,(-12382566),41641312]⟩,⟨[fr253,fr1,fr53,fr4,fr6,fr7,fr59,fr8,fr45,fr89,fr122,fr270,fr271,fr52],[1,4494213,25324921,1586415,283687,3842522,1921436,960668,50,4015951,7151776,1920986,26034476,60259082]⟩,⟨[fr253,fr1,fr94,fr3,fr28,fr5,fr6,fr7,fr59,fr8,fr45,fr89,fr110,fr272],[1,4494213,7913472,38279367,12717137,14303552,283687,3842522,1921436,960668,50,10406031,12382566,16876180]⟩,⟨[fr253,fr1,fr94,fr2,fr4,fr6,fr14,fr59,fr8,fr9,fr108,fr126,fr122,fr273,fr46],[2,8988426,11873874,61836420,3172830,567374,3842522,350,350,1920986,1920986,3841872,13343059,50147966,58681744]⟩]
private theorem frk12:FQ.allOk 14 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr253,fr1,fr2,fr28,fr5,fr6,fr14,fr8,fr89,fr108,fr126,fr110,fr76,fr242,fr274],[1,4494213,41665832,4279047,5865462,283687,1921436,960668,26757593,8438090,16876130,20820656,(-20878569),8438090,350]⟩,⟨[fr253,fr1,fr94,fr2,fr4,fr9,fr123,fr108,fr126,fr46,fr127,fr32,fr147,fr261,fr274],[3,13482639,38246045,44214843,4759245,7136784,16179929,59931876,55143886,88022616,851061,4254780,69235212,9554790,10600020]⟩,⟨[fr253,fr1,fr94,fr2,fr4,fr100,fr9,fr108,fr126,fr125,fr46,fr127,fr32,fr261,fr196],[1,4494213,7355372,30918210,1586415,3533340,41637261,43055696,86111342,11539202,29340872,283687,40676593,3184930,78516666]⟩,⟨[fr253,fr1,fr94,fr2,fr4,fr38,fr7,fr9,fr123,fr108,fr126,fr46,fr32,fr147,fr262],[1,4494213,10857435,8213480,1586415,283687,3842522,1244180,4636811,15438300,12329306,29340872,283512,14000420,1921436]⟩,⟨[fr253,fr1,fr4,fr7,fr108,fr124,fr126,fr125,fr46,fr127,fr35,fr286,fr196,fr287,fr260],[2,8988426,3172830,5673040,2836870,12367284,55142776,12359353,58681744,567374,1921336,39445312,42296884,6369860,21438102]⟩,⟨[fr253,fr1,fr4,fr38,fr7,fr9,fr89,fr108,fr124,fr126,fr125,fr46,fr286,fr196,fr262],[1,4494213,1586415,283687,3842522,960668,6070452,1244355,5638873,25044152,7000210,23270420,11427918,16499767,1921436]⟩,⟨[fr253,fr1,fr4,fr38,fr9,fr89,fr108,fr124,fr126,fr125,fr46,fr286,fr196,fr292,fr293],[1,4494213,1586415,283687,960668,6070452,1244355,5638873,25044152,7000210,23270420,11427918,16499767,3842522,1921436]⟩,⟨[fr253,fr1,fr3,fr4,fr38,fr7,fr9,fr89,fr108,fr126,fr125,fr127,fr178,fr294,fr295],[90,404479170,21977688237,142777350,883903407,96040300,86460120,24618366717,13526374524,27052744548,4255648808,9607180,23152103080,867978757,12507975097]⟩,⟨[fr253,fr1,fr4,fr38,fr7,fr9,fr89,fr108,fr124,fr126,fr46,fr127,fr294,fr296,fr147],[2538,11406312594,4026321270,2250330951,2708336460,2438175384,36928254061,5083776740,9127682312,46678155828,37538879075,270922476,1801255821,959341975,58612631760]⟩,⟨[fr253,fr1,fr94,fr2,fr4,fr38,fr7,fr9,fr108,fr126,fr46,fr127,fr178,fr147,fr297],[9,40447917,186313649,228897475,14277735,1592465,9604030,8646012,15042067,30083684,264067848,960718,126485161,156746756,139274121]⟩,⟨[fr253,fr1,fr94,fr2,fr4,fr7,fr9,fr108,fr124,fr126,fr46,fr127,fr147,fr298,fr287],[4,17976852,58944826,49864495,6345660,11346080,3842672,9516412,14761669,78079300,117363488,1134748,92313616,3415589,12739720]⟩,⟨[fr253,fr1,fr94,fr2,fr4,fr38,fr9,fr108,fr124,fr126,fr46,fr127,fr147,fr298,fr299],[4,17976852,52137178,20364687,6345660,1134608,3842672,4977980,13627061,64464004,117363488,140,56006160,11357845,7683224]⟩,⟨[fr253,fr1,fr94,fr2,fr4,fr14,fr59,fr9,fr108,fr183,fr126,fr125,fr46,fr132,fr134],[2,8988426,6200834,49921566,3172830,3842522,350,1921336,34087319,23656073,68174538,17404664,58681744,29329113,283687]⟩,⟨[fr253,fr1,fr2,fr4,fr14,fr59,fr9,fr108,fr183,fr126,fr125,fr46,fr177,fr144,fr32],[6,26965278,442189190,9518490,11527566,1050,215781126,207270516,385993896,414540732,52213992,322257478,129191026,851061,210017118]⟩,⟨[fr253,fr1,fr21,fr4,fr14,fr59,fr45,fr108,fr46,fr144,fr35,fr286,fr147,fr302,fr303],[1,4494213,754635747,1586415,1921261,175,309182150,(-154591050),338522972,15459105,960668,142208484,630095124,478076702,30634523]⟩,⟨[fr253,fr1,fr2,fr4,fr14,fr59,fr45,fr183,fr46,fr35,fr147,fr304,fr302,fr195],[1,4494213,30918210,1586415,1921261,175,50,12382566,29340872,960668,11730924,18319503,14303552,283687]⟩,⟨[fr253,fr1,fr2,fr4,fr14,fr59,fr9,fr108,fr126,fr125,fr46,fr177,fr144,fr310,fr179],[6,26965278,184859926,9518490,11527566,1050,215781126,207270516,414540732,52213992,193592846,526394,851061,385993896,210017118]⟩,⟨[fr253,fr1,fr2,fr4,fr14,fr59,fr9,fr108,fr124,fr126,fr46,fr177,fr144,fr176,fr315],[6,26965278,112692622,9518490,11527566,1050,12943182,4432572,19681992,87592812,206714174,13647722,851061,104427984,7179174]⟩,⟨[fr253,fr1,fr2,fr4,fr14,fr59,fr108,fr126,fr125,fr46,fr144,fr270,fr320,fr321,fr113],[2,8988426,61269046,3172830,3842522,350,69090172,138180244,17404664,64355484,283687,526394,71927042,1921336,129191026]⟩,⟨[fr253,fr1,fr21,fr4,fr14,fr59,fr9,fr108,fr124,fr126,fr46,fr144,fr176,fr270,fr322],[80,359537040,1608734138,126913200,153700880,14000,76853440,(-362529710),477116034,1183400716,3226036060,43938315,2696006520,1280388566,65181670]⟩,⟨[fr253,fr1,fr2,fr4,fr14,fr59,fr9,fr108,fr124,fr126,fr46,fr176,fr270,fr323,fr324],[7,31459491,53312195,11104905,13448827,1225,6724676,(-62990411),32623055,4511048,205386104,82116468,106804669,69715087,1985809]⟩,⟨[fr253,fr1,fr2,fr4,fr14,fr59,fr9,fr108,fr126,fr125,fr46,fr177,fr144,fr110,fr325],[6,26965278,442189190,9518490,11527566,1050,215781126,207270516,414540732,52213992,322257478,129191026,851061,385993896,210017118]⟩,⟨[fr253,fr1,fr2,fr4,fr14,fr59,fr34,fr45,fr108,fr125,fr46,fr177,fr144,fr326,fr327],[6,26965278,184859926,9518490,11527566,1050,170212770,357447060,(-178723380),52213992,193592846,526394,851061,175976778,385993896]⟩,⟨[fr253,fr1,fr2,fr4,fr14,fr38,fr59,fr9,fr108,fr124,fr126,fr125,fr46,fr177,fr328],[12,53930556,11351197,19036980,23055132,3404244,2100,11528016,14932260,82882023,361392012,84002520,432227642,80137178,76077735]⟩,⟨[fr253,fr1,fr94,fr4,fr14,fr59,fr9,fr89,fr123,fr108,fr124,fr126,fr125,fr46,fr201],[1,4494213,16072978,1586415,1921261,175,960668,15715810,8831331,28873096,2836520,33766898,11539202,13625062,283687]⟩,⟨[fr253,fr1,fr2,fr4,fr14,fr38,fr8,fr89,fr108,fr183,fr126,fr125,fr76,fr242,fr274],[1,4494213,84166243,1586415,1921436,283687,960668,62042330,29438720,55821706,58877390,7000210,(-32701458),29155033,350]⟩,⟨[fr253,fr94,fr2,fr3,fr28,fr5,fr6,fr14,fr84,fr8,fr123,fr108,fr244,fr202,fr203],[3,22304775,19410097,29694190,12837141,17596386,851061,5764308,350,2882004,4493964,13481542,11832728,(-4495561),(-13482639)]⟩,⟨[fr253,fr94,fr2,fr3,fr28,fr5,fr6,fr14,fr84,fr8,fr123,fr108,fr244,fr207,fr208],[3,22304775,19410097,29694190,12837141,17596386,851061,5764308,350,2882004,4493964,13481542,11832728,(-1348),4494213]⟩,⟨[fr253,fr94,fr2,fr3,fr28,fr5,fr6,fr14,fr59,fr8,fr107,fr123,fr108,fr244,fr241],[3,22304425,19410447,29696640,12837141,17596386,851061,5763783,525,2882004,8987078,4493614,13480842,11833428,4495561]⟩]
private theorem frk13:FQ.allOk 14 frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointE64_0_63:EvenRules53 64 ⟨48819126,46734500,-44578460,18874260,18147647,-36484871,-21415515,1500000,5669098,50,334244,100,93800,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un yn erz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 2 ζ h.q.hc h.q.hv.1 h.so h.pay.pos h.pay.pole.1 un ay ez erz kz d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pos h.pay.pole.1 un ay erz d0x0 d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 5 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ya az d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 7 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 5 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 9 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 un ay erz az d1x1 d1x2 d1x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 10 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 un ay ez az d0x0 d1x3 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 h.pay.floor un ay ez erz az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 1 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ue yn hg d2x0 d3x0 d4x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 2 ζ h.q.hc h.q.he.2 h.q.hK h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg d1x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 h.q.hv.1 h.q.hv.2 h.b0 h.so re ie d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 3 ζ h.q.hc h.q.he.2 h.bi h.pay.pos un ut yn hg d1x0 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.hv.1 h.q.hv.2 hw d2x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un ut yn hg d2x0 d5x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos un ut yn hg d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 2 h.q.hv.1 h.q.hv.2 hw d0x0 d4x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases step53 w (3) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos un ut yn hg d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 7 ζ h.q.hc h.q.he.2 h.bi h.pay.pos un ut yn hg d1x0 d2x0 d3x0 d5x0 d6x0
       ·rcases step53 r (3) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 8 ζ h.q.hc h.q.he.2 h.so h.pay.pos un ut yn hg hw d1x0 d2x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 9 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos un ut yn hg hw d4x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos un ut yn hg d1x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 2 h.q.hv.1 h.q.hv.2 hw d0x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg hw d0x0 d5x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn hg d1x0 d1x2 d1x3 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn hg d1x0 d1x2 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 d1x3 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg d0x0 d1x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 3 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 un yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.pay.pole.1 av yn ay rb hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 17 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn hg d0x0 d3x0 d3x3 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 4 h.q.hv.2 hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 19 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.pay.pole.1 h.pay.floor un av yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 av yn ay rb hg ie hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 21 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 22 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn hg d3x0 d4x0 d5x0 d5x3
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 23 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 un yn hg hw d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 24 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg hw d5x0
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
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 r (50) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0
    ·rcases step53 w (77) with d3x0|d3x0
     ·rcases step53 i (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 25 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay cm hg high.eq d0x0 d3x0 d5x0
      ·rcases splitMultiple53 hb0 (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 26 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 un yn cm hg la high.eq d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 27 ζ h.q.he.2 h.bi h.pay.pos un ut yn cm hg d0x0 d2x0 d3x0 d4x0 d5x0
     ·rcases step53 k (37) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 5 h.q.hv.1 h.q.hv.2 h.b0 h.so d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 h.q.he.2 d1x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 28 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ay cm hg high.eq d1x0 d5x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 29 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.floor un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d3x1
     ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 30 ζ h.q.hc h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d3x3 d4x0
     ·rcases step53 b (0) with d4x0|d4x0
      ·rcases step53 i (0) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 lm high.eq high.w2 d1x0 d2x0 d3x1 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 31 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un yn lm high.eq d0x0 d2x0 d3x3 d4x0 d6x0 d7x0
        ·rcases step53 p (147) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 0 ay high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d3x3 d6x0 d7x0 d8x0
          ·rcases step53 a (4) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 1 high.eq high.w5 d0x0 d1x0 d2x0 d3x3 d5x0 d6x0 d7x0 d9x0
           ·rcases step53 r (45) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 1 hg high.eq high.w5 d0x0 d3x1 d5x0 d9x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 d10x0 d11x0
             ·rcases step53 p (121) with d12x0|d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 1 ay high.eq high.w5 d0x0 d1x0 d2x0 d3x3 d5x0 d11x0 d12x0 d13x0
               ·rcases step53 k (54) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 2 high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d3x3 d5x0 d12x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 0 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d3x3 d4x0 d14x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 1 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x3 d4x0 d11x0 d13x0
               ·rcases step53 k (54) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 3 ya high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d5x0 d13x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 2 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay high.eq high.w5 d0x0 d2x0 d3x3 d4x0 d12x0 d14x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 3 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x3 d4x0 d6x0 d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 4 ya lm high.w5 d0x0 d1x0 d2x0 d3x1 d5x0 d8x0 d9x0
           ·rcases step53 a (4) with d10x0|d10x0
            ·rcases step53 p (154) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 5 h.q.he.2 high.eq d0x0 d2x0 d3x3 d5x0 d6x0 d9x0 d10x0 d11x0
             ·rcases step53 r (44) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 2 ya hg lm d0x0 d3x1 d6x0 d8x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 4 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un high.eq d0x0 d2x0 d4x0 d8x0 d9x0 d10x0 d11x0 d12x0
            ·rcases step53 r (45) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 1 hg high.eq high.w5 d0x0 d3x1 d5x0 d10x0 d11x0
             ·rcases splitGap53 h.q.hp (by decide) (22) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 5 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d7x0 d12x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.he.2 d0x0 d3x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 2 h.q.he.2 h.bi d0x0 d3x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d3x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d3x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn lm la high.eq d0x0 d2x0 d2x1
    ·rcases step53 w (256) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 8 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 un yn la high.eq d2x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 9 ζ h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un yn d0x0 d2x0 d2x1 d3x0 d4x0 d5x0
     ·rcases step53 k (128) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.hv.1 h.q.hv.2 ay ie lm high.eq d2x0 d3x0 d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 6 h.q.hv.1 h.b0 h.so d3x0 d4x0 d6x0
        ·rcases step53 w (257) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (7) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 10 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un ut ay high.eq d2x0 d2x1 d3x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 11 ζ h.q.he.2 h.bi h.pay.pos un ut ya high.eq d0x0 d2x0 d2x1 d5x0 d6x0 d7x0 d8x0
         ·rcases step53 k (127) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 7 h.q.hv.1 h.q.hv.2 h.b0 h.so d7x0 d8x0
          ·rcases step53 r (129) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 3 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d7x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (64) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 12 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un ut ay high.eq d2x0 d2x1 d4x0 d10x0
      ·rcases splitGap53 h.q.hp (by decide) (64) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.hv.1 h.q.hv.2 ay ie lm high.eq d2x0 d3x0 d6x0
        ·rcases step53 b (0) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 4 h.q.he.2 ya lm high.w5 d3x0 d5x0 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 13 ζ h.q.he.2 h.pay.pos un ut lm high.eq d0x0 d2x0 d2x1 d4x0 d5x0 d6x0 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 14 ζ h.q.he.2 h.bi h.pay.pos un ut lm high.eq d0x0 d2x0 d2x1 d4x0 d5x0 d6x0 d7x0
       ·rcases step53 w (258) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 15 ζ h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un ay high.eq d0x0 d2x0 d2x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 16 ζ h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 un ay high.eq high.w5 d0x0 d2x0 d2x1 d4x0 d6x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 17 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn cm lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 18 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn cm hg high.eq d0x0 d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x4 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn high.eq high.w2 d0x0 d0x1 d1x0 d2x0 d3x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 2 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 3 ie high.w2 d0x0 d0x1 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 3 ie high.w2 d0x0 d0x1 d3x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 20 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn high.eq high.w2 d0x0 d0x1 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 5 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 21 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn high.eq d0x0 d0x1 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 22 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn cm high.eq high.w2 d0x0 d0x1 d2x1
theorem pointE64_1_63:EvenRules53 64 ⟨32504625,30918210,-29340872,11730924,12382566,-24112891,-14303552,960668,4494213,30049828,283687,100,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 14 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos yn ay ezr erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 15 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut yn erz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 16 ζ h.q.hc h.q.hv.1 h.so h.pay.pos h.pay.pole.1 ut ay ez erz kz d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 17 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pos h.pay.pole.1 ut ay erz d0x0 d1x1 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 18 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 19 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 20 ζ h.q.hc h.q.hi h.so h.pay.pos h.pay.pole.1 ut ay ez erz az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 21 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut erz d0x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 20 ζ h.q.hc h.q.hi h.so h.pay.pos h.pay.pole.1 ut ay ez erz az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 21 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut erz d0x0 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 22 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 ut ay erz az d1x1 d1x2 d1x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 23 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 ut ay ez az d0x0 d1x3 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 21 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut erz d0x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 24 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 25 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 h.pay.floor ut ay ez erz az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 26 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hK h.b0 h.so h.pay.pos h.pay.pole.1 uk yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 23 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.pay.pos h.pay.pole.1 ur yn hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with d0x0|d0x0
  ·rcases step53 r (42) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 4 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d3x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases step53 k (52) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.q.hv.1 h.q.hv.2 ie lm high.eq d3x0 d5x0 d6x0
        ·rcases splitGap53 h.modT (by decide) (5) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 24 ζ h.q.hc h.bi av yn lm high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 25 ζ h.q.hc h.bi h.pay.floor un yn lm high.eq d0x0 d1x0 d2x0 d3x0 d5x0 d6x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 26 ζ h.q.hc h.bi h.pay.pole.1 ut yn high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x2 d4x3 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 6 lm high.eq d0x0 d1x0 d3x0 d5x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 27 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 ut yn lm high.eq d0x0 d2x0 d4x3 d5x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.he.2 d2x0 d4x1 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 2 h.q.he.2 h.bi d2x0 d4x1 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 7 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 7 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d4x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 8 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d2x0 d2x1
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·rcases step53 k (37) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 28 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un ut yn hg ie la high.eq d4x0
      ·rcases step53 i (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 7 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 29 ζ h.q.hc h.q.hv.2 h.bi h.pay.pos un ut yn hg ie d2x0 d3x0 d4x0 d5x0
     ·rcases step53 k (38) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 30 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos un ut yn hg ie d3x0 d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 ut yn ay high.eq d1x0 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 0 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 yn ie high.eq d1x0 d3x0 d5x0 d5x1 d5x5
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 8 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases splitGap53 h.modT (by decide) (5) with d7x0|d7x0
         ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi ay lm high.eq d1x0 d3x0 d4x1 d5x0 d6x0 d7x0 d8x0
          ·rcases step53 p (53) with d9x0|d9x0
           ·rcases step53 r (44) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 8 h.q.hv.1 hg ie lm d0x0 d8x2 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 2 h.q.he.1 um ay high.eq d1x0 d2x0 d4x1 d5x0 d7x0 d9x0 d10x0
           ·rcases step53 r (44) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 8 h.q.hv.1 hg ie lm d0x0 d8x2 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi um ay high.eq d1x0 d2x0 d3x0 d4x1 d5x0 d7x0 d10x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ay lm high.eq d1x0 d3x0 d5x0 d6x0 d7x0
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases step53 r (44) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 9 h.q.hv.1 ya hg ie lm d0x0 d5x0 d7x0
         ·rcases step53 T (20) with d8x0|d8x0
          ·rcases step53 k (52) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 10 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 4 ζ h.q.hc h.bi un high.eq high.w5 d1x0 d2x0 d3x0 d4x1 d5x0 d6x0 d7x0 d8x0 d9x0
          ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
           ·rcases splitGap53 h.modT (by decide) (5) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 5 ζ h.q.hc h.bi h.pay.floor un ay ie high.eq high.w5 d1x0 d2x0 d3x0 d6x0 d7x0 d10x0
           ·rcases splitGap53 h.modT (by decide) (4) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 um d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 6 ζ h.q.hc h.bi h.pay.floor ay ie high.eq high.w5 d1x0 d2x0 d3x0 d6x0 d7x0 d9x0 d10x0
        ·rcases step53 p (47) with d7x0|d7x0
         ·rcases step53 a (6) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 7 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ay ie high.eq d1x0 d2x0 d4x1 d6x0 d7x0 d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 11 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d6x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 8 ζ h.q.hc h.bi h.pay.floor un ay ie high.eq high.w5 d1x0 d3x0 d4x1 d7x0 d8x0 d9x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 11 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d6x0 d8x0
          ·rcases step53 w (88) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ay high.eq d1x0 d3x0 d4x1 d6x0 d8x0 d9x0
           ·rcases step53 T (20) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ay high.eq high.w5 d1x0 d3x0 d4x1 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor ay high.eq high.w5 d1x0 d3x0 d4x1 d8x0 d9x0 d10x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x3 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 12 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x0 d4x1 d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 h.q.hi d3x0 d4x1 d8x0
          ·rcases step53 p (151) with d9x0|d9x0
           ·rcases step53 a (4) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 9 h.q.he.2 high.eq d0x0 d1x0 d3x0 d4x1 d4x3 d7x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 13 h.q.he.2 hg high.eq high.w5 d3x0 d4x1 d6x0 d10x0
           ·rcases step53 w (87) with d10x0|d10x0
            ·rcases step53 p (154) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 14 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut hg high.eq d3x0 d4x3 d5x0 d6x0 d7x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut hg d0x0 d3x0 d5x0 d7x0 d8x0 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 9 h.q.he.2 high.w5 d1x0 d3x0 d4x1 d6x0 d10x0
        ·rcases step53 r (46) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 3 h.q.hi d3x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 16 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d1x0 d2x0 d3x0 d4x1 d4x3 d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (23) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 i (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 14 h.q.he.2 ya hg high.eq high.w5 d8x0 d9x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.he.2 d3x0 d4x1 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 2 h.q.he.2 h.bi d3x0 d4x1 d10x0
           ·rcases step53 k (54) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 15 h.q.he.2 high.w5 d1x0 d2x0 d3x0 d4x1 d9x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (25) with d11x0|d11x0
             ·rcases step53 a (14) with d12x0|d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d3x0 d4x1 d4x3 d10x0 d13x0
               ·rcases step53 r (50) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 4 h.q.he.2 ya hg high.eq high.w5 d3x0 d4x1 d13x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut high.eq d1x0 d2x0 d3x0 d4x3 d11x0 d12x0 d13x0 d14x0
              ·rcases step53 p (69) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 19 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d3x0 d4x3 d10x0 d11x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 20 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d3x0 d10x0 d11x0 d12x0 d13x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 21 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d1x0 d2x0 d3x0 d4x1 d4x3 d11x0 d12x0
              ·rcases step53 w (93) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 22 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ya hg high.eq d2x0 d3x0 d4x1 d4x3 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 23 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 h.pay.floor ut ay high.eq high.w5 d1x0 d2x0 d3x0 d4x1 d13x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 24 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie lm high.eq high.w5 d1x0 d2x0 d3x0 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 24 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie lm high.eq high.w5 d1x0 d2x0 d3x0 d4x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 25 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 h.pay.floor yn ie high.eq d0x0 d1x0 d2x0 d3x0 d3x1 d3x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 26 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 av yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 27 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 av yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk13 28 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut yn cm lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
