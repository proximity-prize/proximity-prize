import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1947423700 (.sub (.v 0) (.v 1))) (.mul 1649501500 (.v 1))) (.mul (-1548511500) (.v 2))) (.mul 554389700 (.v 3))) (.mul 725473000 (.sub (.v 4) (.v 5)))) (.mul 1669505200 (.v 6))) (.mul (-770690900) (.sub (.v 7) (.v 5)))) (.mul 261579000 (.v 8))) (.mul 23285600 (.v 9))) (.mul 172056500 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr5:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr6:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr7:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr10:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1947423700 (.sub (.v 0) (.v 1))) (.mul 1649501500 (.v 1))) (.mul (-1548511500) (.v 2))) (.mul 554389700 (.v 3))) (.mul 725473000 (.sub (.v 4) (.v 5)))) (.mul 1669505200 (.v 6))) (.mul (-770690900) (.sub (.v 7) (.v 5)))) (.mul 261579000 (.v 8))) (.mul 5000 (.v 6))) (.mul 23285600 (.v 9))) (.mul 172056500 (.v 10))) (.mul 5000 (.v 11))) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr14:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr15:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr16:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr18:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr19:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr20:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr21:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr22:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr23:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr25:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr26:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr27:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr28:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr29:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 21))
private noncomputable def fr30:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 64 (.k 2))
private noncomputable def fr31:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 12)) (.v 6)) (.v 9)
private noncomputable def fr32:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 12) (.v 0))) (.v 6))
private noncomputable def fr33:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 12)) (.v 4))
private noncomputable def fr34:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr35:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr36:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr37:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr38:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr39:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def fr40:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr41:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr42:FQ.R:=.eq (.v 4) (.mul 2 (.k 64))
private noncomputable def fr43:FQ.R:=.eq (.v 4) (.mul 3 (.k 64))
private noncomputable def fr44:FQ.R:=.le (.mul 4 (.k 64)) (.v 4)
private noncomputable def fr45:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 12))
private noncomputable def fr46:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12))
private noncomputable def fr47:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 12))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)))) (.mul 2 (.v 9))
private noncomputable def fr48:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr49:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr50:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def fr51:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr52:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 12))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr53:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr54:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def fr55:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr56:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.k 0)
private noncomputable def fr57:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr58:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr59:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr60:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 2))
private noncomputable def fr61:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr62:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 12)
private noncomputable def fr63:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr64:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def fr65:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr66:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr67:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr68:FQ.R:=.le (.v 3) (.k 38)
private noncomputable def fr69:FQ.R:=.le (.v 12) (.k 1)
private noncomputable def fr70:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 3)
private noncomputable def fr71:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr72:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr73:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr74:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr75:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr76:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fr77:FQ.R:=.le (.v 4) (.k 52)
private noncomputable def fr78:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 4)
private noncomputable def fr79:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 26))
private noncomputable def fr80:FQ.R:=.le (.mul 2 (.add (.k 26) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr81:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr82:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr83:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr84:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def fr85:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr86:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr87:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr88:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr89:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr90:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr91:FQ.R:=.le (.v 12) (.add (.k 1) (.sub (.v 12) (.v 13)))
private noncomputable def fr92:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul 2 (.k 1))
private noncomputable def fr93:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr94:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 5))
private noncomputable def fr95:FQ.R:=.le (.mul 4 (.add (.k 5) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr96:FQ.R:=.le (.sub (.v 12) (.v 13)) (.v 12)
private noncomputable def fr97:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr98:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def fr99:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr100:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr101:FQ.R:=.le (.v 9) (.k 47)
private noncomputable def fr102:FQ.R:=.le (.v 12) (.k 6)
private noncomputable def fr103:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr104:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr105:FQ.R:=.le (.v 7) (.k 88)
private noncomputable def fr106:FQ.R:=.le (.v 10) (.k 20)
private noncomputable def fr107:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 7)
private noncomputable def fr108:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 10)
private noncomputable def fr109:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr110:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr111:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 12))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)))) (.mul 2 (.v 9))
private noncomputable def fr112:FQ.R:=.le (.v 9) (.k 189)
private noncomputable def fr113:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def fr114:FQ.R:=.le (.add (.k 189) (.k 1)) (.v 9)
private noncomputable def fr115:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 12))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr116:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr117:FQ.R:=.eq (.v 12) (.k 1)
private noncomputable def fr118:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr119:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fr120:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr121:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr122:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr123:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr124:FQ.R:=.le (.v 2) (.k 54)
private noncomputable def fr125:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr126:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 2))
private noncomputable def fr127:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def fr128:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr129:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def fr130:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 22))
private noncomputable def fr131:FQ.R:=.le (.v 2) (.k 46)
private noncomputable def fr132:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr133:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr134:FQ.R:=.eq (.v 3) (.k 64)
private noncomputable def fr135:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr136:FQ.R:=.le (.v 0) (.k 54)
private noncomputable def fr137:FQ.R:=.le (.v 4) (.k 7)
private noncomputable def fr138:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 1)
private noncomputable def fr139:FQ.R:=.le (.add (.k 7) (.k 1)) (.v 0)
private noncomputable def fr140:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 3))
private noncomputable def fr141:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr142:FQ.R:=.le (.v 3) (.k 54)
private noncomputable def fr143:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr144:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr145:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr146:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 24))
private noncomputable def fr147:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 3)
private noncomputable def fr148:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul 2 (.k 6))
private noncomputable def fr149:FQ.R:=.le (.mul 2 (.add (.k 24) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr150:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def fr151:FQ.R:=.le (.v 2) (.k 50)
private noncomputable def fr152:FQ.R:=.le (.v 12) (.k 14)
private noncomputable def fr153:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 4)
private noncomputable def fr154:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 7)
private noncomputable def fr155:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr156:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr157:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr158:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def fr159:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 25))
private noncomputable def fr160:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 2)
private noncomputable def fr161:FQ.R:=.le (.v 6) (.k 74)
private noncomputable def fr162:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 12)
private noncomputable def fr163:FQ.R:=.le (.add (.k 74) (.k 1)) (.v 9)
private noncomputable def fr164:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr165:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr166:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul 2 (.k 8))
private noncomputable def fr167:FQ.R:=.le (.mul 2 (.add (.k 8) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def fr168:FQ.R:=.le (.v 7) (.k 93)
private noncomputable def fr169:FQ.R:=.le (.v 6) (.k 18)
private noncomputable def fr170:FQ.R:=.le (.add (.k 93) (.k 1)) (.v 4)
private noncomputable def fr171:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 3)) (.v 5)
private noncomputable def fr172:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 2))
private noncomputable def fr173:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr174:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def fr175:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 7)
private noncomputable def fr176:FQ.R:=.le (.v 5) (.k 52)
private noncomputable def fr177:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr178:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 12)
private noncomputable def fr179:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 9)
private noncomputable def fr180:FQ.R:=.le (.v 3) (.k 55)
private noncomputable def fr181:FQ.R:=.le (.add (.k 55) (.k 1)) (.v 3)
private noncomputable def fr182:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr183:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr184:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def fr185:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr186:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def fr187:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr188:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr109,fr72],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr71,fr72,fr73],[1,1,1]⟩,⟨[fr71,fr139,fr140],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr3,fr141,fr122,fr36],[2,1,1,3]⟩,⟨[fr164,fr141,fr122,fr165],[3,1,1,2]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr3,fr120,fr122,fr131,fr132],[2,1,1,3,3]⟩,⟨[fr40,fr6,fr144,fr36,fr145],[3,2,1,1,2]⟩]
private theorem frk3:FQ.allOk 4 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr133,fr134,fr135,fr136,fr137,fr138],[2,4,1,2,2,4]⟩]
private theorem frk4:FQ.allOk 5 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr17,fr18,fr10,fr19,fr20,fr21,fr22],[3,2,3,4,1,1,6]⟩,⟨[fr40,fr17,fr18,fr10,fr21,fr41,fr42],[5,3,3,3,1,6,(-4)]⟩,⟨[fr40,fr17,fr18,fr10,fr21,fr41,fr43],[5,3,3,3,1,6,(-4)]⟩,⟨[fr40,fr17,fr18,fr10,fr21,fr41,fr44],[5,3,3,3,1,6,4]⟩]
private theorem frk5:FQ.allOk 6 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr17,fr18,fr53,fr20,fr54,fr55,fr41,fr56],[6,4,2,2,2,3,3,3]⟩,⟨[fr40,fr18,fr53,fr55,fr57,fr41,fr58,fr59],[3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[fr17,fr18,fr83,fr103,fr87,fr88,fr104,fr90],[10,4,6,2,8,5,2,10]⟩,⟨[fr3,fr55,fr118,fr119,fr120,fr121,fr122,fr48],[8,3,9,6,1,3,4,6]⟩,⟨[fr125,fr103,fr86,fr87,fr88,fr123,fr122,fr90],[9,2,2,8,5,5,5,10]⟩,⟨[fr40,fr55,fr128,fr119,fr120,fr122,fr169,fr170],[11,8,2,24,5,5,8,18]⟩,⟨[fr3,fr55,fr57,fr118,fr119,fr121,fr58,fr59],[5,2,1,6,4,3,(-1),5]⟩]
private theorem frk6:FQ.allOk 7 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr40,fr127,fr53,fr55,fr128,fr120,fr122,fr129,fr130],[29,10,12,(-10),2,5,5,10,18]⟩,⟨[fr40,fr127,fr53,fr55,fr128,fr120,fr122,fr150,fr151],[11,10,12,(-10),2,5,5,10,18]⟩,⟨[fr125,fr85,fr103,fr87,fr88,fr123,fr122,fr154,fr124],[22,(-2),4,12,9,10,10,2,18]⟩,⟨[fr171,fr172,fr173,fr87,fr174,fr175,fr176,fr177,fr109],[9,8,20,96,36,1,9,49,379]⟩]
private theorem frk7:FQ.allOk 8 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr23,fr24,fr25,fr1,fr17,fr26,fr27,fr28,fr29,fr30],[5,7,3,3,1,1,6,(-3),5,1]⟩,⟨[fr24,fr17,fr26,fr27,fr74,fr28,fr30,fr75,fr76,fr77],[7,1,1,6,3,(-3),1,3,3,8]⟩,⟨[fr17,fr82,fr83,fr84,fr85,fr86,fr87,fr88,fr89,fr90],[3,1,3,1,4,2,4,2,1,4]⟩,⟨[fr3,fr82,fr85,fr86,fr87,fr88,fr123,fr122,fr124,fr89],[8,6,6,12,12,3,4,4,6,6]⟩,⟨[fr3,fr82,fr85,fr87,fr88,fr123,fr122,fr124,fr126,fr104],[8,6,6,12,3,4,4,6,6,12]⟩,⟨[fr125,fr155,fr156,fr157,fr122,fr158,fr159,fr160,fr109,fr161],[62,(-10),6,4,20,1,34,40,32,2]⟩]
private theorem frk8:FQ.allOk 9 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11],[1,261579000,2381093850,355754450,436185200,13884350,266588650,31333550,23285600,172056500,45217900,711588650]⟩]
private theorem frk9:FQ.allOk 11 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr12,fr1,fr2,fr3,fr13,fr6,fr7,fr8,fr9,fr10,fr14,fr15,fr16],[1,261579000,1229778100,1041347850,231976950,20727350,277194850,23285600,172056500,45217900,5000,439732100,493496050]⟩,⟨[fr12,fr1,fr2,fr3,fr24,fr17,fr7,fr8,fr10,fr14,fr60,fr65,fr66],[3,784737000,6197957500,1867029300,654787900,431314000,1325080600,69856800,1167992700,15000,493496050,1189426900,516169500]⟩,⟨[fr12,fr1,fr2,fr24,fr17,fr7,fr8,fr10,fr67,fr14,fr15,fr65,fr68],[1,261579000,2030334200,1898901100,472768700,770690900,23285600,389330900,172056500,5000,364649000,725473000,986992100]⟩,⟨[fr12,fr1,fr3,fr24,fr17,fr7,fr8,fr9,fr10,fr14,fr60,fr78,fr79],[3,784737000,1867029300,654787900,431314000,1325080600,69856800,516169500,135653700,15000,493496050,6197957500,5008530600]⟩,⟨[fr12,fr1,fr2,fr3,fr24,fr17,fr7,fr8,fr9,fr10,fr14,fr60,fr80],[3,784737000,6197957500,1867029300,654787900,431314000,1325080600,69856800,516169500,135653700,15000,493496050,1189426900]⟩]
private theorem frk10:FQ.allOk 12 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr12,fr1,fr25,fr6,fr31,fr10,fr32,fr33,fr34,fr35,fr36,fr37,fr38,fr39],[27,7062633000,21001607850,8043899400,370626450,3801730800,18016242800,55709778600,64754068400,60211084700,20808202650,14128461750,258084750,39354451000]⟩,⟨[fr12,fr1,fr6,fr9,fr10,fr33,fr34,fr35,fr36,fr37,fr45,fr46,fr47,fr39],[1,261579000,297922200,172056500,45217900,953610300,2573083750,3132192150,968259550,510050850,256930350,580251950,11642800,1907215600]⟩,⟨[fr12,fr48,fr49,fr6,fr9,fr10,fr50,fr32,fr33,fr34,fr36,fr37,fr51,fr52],[1,1578723500,699208300,297922200,172056500,45217900,261579000,946428300,2023648600,1909346500,2387902000,510050850,606534500,11642800]⟩,⟨[fr12,fr1,fr24,fr49,fr17,fr7,fr8,fr9,fr10,fr14,fr15,fr33,fr60,fr61],[1,261579000,1948207350,1008123350,479812450,777734650,23285600,172056500,45217900,2016251700,385780250,(-1008123350),500539800,1283729950]⟩,⟨[fr12,fr1,fr2,fr3,fr24,fr17,fr7,fr8,fr62,fr14,fr33,fr60,fr63,fr64],[1,261579000,1669510200,384457720,773328520,223066460,520988660,23285600,237885380,475775760,(-237885380),243793810,551493520,379437020]⟩,⟨[fr12,fr1,fr2,fr3,fr6,fr8,fr9,fr10,fr15,fr33,fr39,fr60,fr69,fr70],[1,261579000,120998700,3198013000,297922200,23285600,172056500,45217900,1548511500,22608950,45212900,374040975,22608950,1302471650]⟩,⟨[fr12,fr1,fr48,fr24,fr25,fr17,fr7,fr9,fr31,fr10,fr14,fr33,fr60,fr81],[1,261579000,918914000,3091861700,355652100,1099721800,1397644000,172056500,23285600,45217900,2565143600,(-1282569300),1027306750,1305854900]⟩,⟨[fr12,fr1,fr24,fr6,fr31,fr10,fr15,fr33,fr39,fr37,fr38,fr100,fr101,fr102],[9,2354211000,164498422875,2681299800,6234856125,1267243600,178435026375,91905693900,183811342800,29154743150,86028250,156744437200,6111313975,85240696525]⟩,⟨[fr12,fr1,fr24,fr6,fr31,fr10,fr15,fr33,fr97,fr39,fr37,fr38,fr101,fr93],[324,84751596000,278427781750,96526792800,26499515750,45620769600,780145507750,41984600750,98619801100,478446785900,58720675825,3097017000,22051998350,398057717150]⟩,⟨[fr12,fr1,fr2,fr3,fr6,fr31,fr10,fr15,fr33,fr39,fr38,fr100,fr93,fr105],[9,2354211000,8725612100,24952310350,2681299800,123542150,1267243600,13936603500,553683400,1107321800,86028250,7082940400,9418974500,8597268300]⟩,⟨[fr12,fr1,fr2,fr3,fr6,fr10,fr15,fr33,fr97,fr39,fr37,fr38,fr93,fr106],[1,261579000,793574500,1807643500,297922200,278073900,1548511500,116428000,278073900,1345146600,135197300,23285600,1215419100,247084300]⟩,⟨[fr12,fr1,fr2,fr3,fr6,fr31,fr10,fr15,fr33,fr97,fr39,fr93,fr107,fr108],[1,261579000,518663600,1540211150,297922200,23285600,45217900,1548511500,23285600,187189650,795324800,740674500,95400550,172056500]⟩,⟨[fr12,fr1,fr2,fr3,fr6,fr9,fr10,fr33,fr110,fr39,fr37,fr47,fr36,fr69],[1,261579000,4740165500,1160503900,297922200,172056500,45217900,1790792600,3070655300,3581580200,510050850,11642800,1548511500,1674364600]⟩,⟨[fr12,fr1,fr6,fr9,fr10,fr15,fr33,fr110,fr39,fr37,fr45,fr36,fr111,fr112],[31,8108949000,9235588200,5333751500,1401754900,17615123300,61461171800,10952509900,122922188600,41330978350,45092202800,30388733200,1636896900,2551940200]⟩,⟨[fr12,fr1,fr2,fr3,fr6,fr9,fr10,fr33,fr39,fr37,fr45,fr36,fr113,fr114],[3,784737000,2403587300,4948504500,893766600,516169500,135653700,1370298500,2740582000,831584550,2604943300,4645534500,1234644800,69856800]⟩,⟨[fr12,fr1,fr3,fr6,fr9,fr10,fr33,fr110,fr39,fr37,fr45,fr36,fr81,fr115],[1,261579000,2088128100,297922200,172056500,45217900,953610300,559108400,1907215600,510050850,1300994400,2012323600,230956100,11642800]⟩,⟨[fr12,fr1,fr3,fr6,fr9,fr10,fr15,fr33,fr110,fr39,fr37,fr47,fr116,fr117],[1,261579000,5900669400,297922200,172056500,45217900,4740165500,1790792600,3070655300,3581580200,510050850,11642800,(-3191654000),1674364600]⟩,⟨[fr12,fr1,fr3,fr6,fr9,fr10,fr33,fr110,fr39,fr37,fr51,fr36,fr46,fr111],[1,261579000,2088128100,297922200,172056500,45217900,953610300,559108400,1907215600,510050850,1300994400,2012323600,837182300,11642800]⟩,⟨[fr12,fr1,fr9,fr10,fr33,fr97,fr39,fr37,fr51,fr36,fr115,fr142,fr143,fr122],[1,261579000,172056500,45217900,(-116428000),510929900,1810858600,717337300,315255700,2096623200,11642800,414572900,1279890900,297922200]⟩,⟨[fr12,fr1,fr3,fr6,fr9,fr10,fr33,fr97,fr39,fr51,fr36,fr115,fr146,fr147],[1,261579000,1416143160,297922200,172056500,45217900,(-116428000),223994980,663118920,454951080,2236318580,11642800,286934920,1020101700]⟩,⟨[fr12,fr1,fr3,fr6,fr9,fr10,fr33,fr39,fr37,fr36,fr115,fr61,fr152,fr153],[1,261579000,1626215900,297922200,172056500,45217900,2023648600,4047292200,510050850,1781367500,11642800,1203798200,2140076600,4973021500]⟩,⟨[fr12,fr1,fr9,fr10,fr14,fr33,fr97,fr37,fr36,fr61,fr162,fr122,fr109,fr163],[7,1831053000,1204395500,316525300,7095627600,(-12096703300),4274453500,1940363950,10839580500,20235478400,12096703300,2085455400,7740301600,162999200]⟩,⟨[fr12,fr1,fr6,fr9,fr10,fr33,fr97,fr39,fr37,fr36,fr178,fr179,fr143,fr180],[1,261579000,297922200,172056500,45217900,(-142341200),329900300,1034913800,368234700,1548511500,142341200,23285600,2329310800,182079700]⟩,⟨[fr12,fr1,fr3,fr6,fr9,fr31,fr10,fr33,fr97,fr39,fr36,fr178,fr143,fr181],[9,2354211000,402299600,2681299800,1548508500,209570400,406961100,(-172031800),1589306300,6013116600,13936603500,381602200,18413774800,6666070500]⟩,⟨[fr12,fr1,fr2,fr3,fr6,fr9,fr10,fr15,fr32,fr33,fr97,fr39,fr37,fr182],[1,261579000,2013710200,103226800,297922200,172056500,45217900,1548511500,405139700,1331847100,278073900,2155426000,742906850,23285600]⟩,⟨[fr12,fr2,fr3,fr24,fr6,fr7,fr8,fr9,fr10,fr32,fr33,fr183,fr184,fr185],[3,5270049700,1804847250,1464527100,62182050,831584550,69856800,516169500,135653700,261519100,784557300,695930850,(-261713800),(-784737000)]⟩,⟨[fr12,fr2,fr3,fr24,fr6,fr7,fr8,fr9,fr10,fr32,fr33,fr183,fr186,fr187],[3,5270049700,1804847250,1464527100,62182050,831584550,69856800,516169500,135653700,261519100,784557300,695930850,(-134800),261579000]⟩,⟨[fr12,fr2,fr3,fr24,fr6,fr7,fr8,fr9,fr10,fr50,fr32,fr33,fr183,fr188],[3,5270049700,1804847250,1464527100,62182050,831584550,69856800,516169500,135653700,523023200,261519100,784557300,695930850,261713800]⟩]
private theorem frk11:FQ.allOk 13 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr12,fr1,fr2,fr3,fr6,fr31,fr91,fr15,fr32,fr33,fr39,fr38,fr92,fr93,fr94],[13,3400527000,6616962550,26336886600,3872988600,108047350,1375290950,20130649500,3962604850,14344480100,12838475800,194665450,1375290950,15858062900,1267243600]⟩,⟨[fr12,fr1,fr2,fr3,fr6,fr31,fr10,fr91,fr15,fr32,fr33,fr39,fr92,fr93,fr95],[3,784737000,1227506050,5044518750,893766600,69856800,1167992700,137683650,4645534500,794653150,2591499900,2004372200,137683650,2222023500,516169500]⟩,⟨[fr12,fr1,fr24,fr6,fr31,fr10,fr96,fr15,fr33,fr97,fr39,fr37,fr38,fr98,fr99],[54,14125266000,3068987275,16087798800,741252900,7603461600,44685392575,86688608275,(-41363292175),30556569875,39499425150,28256923500,516169500,44685392575,67900182675]⟩,⟨[fr12,fr1,fr6,fr9,fr10,fr96,fr14,fr33,fr97,fr51,fr36,fr115,fr99,fr98,fr93],[29,7585791000,8639743800,4989638500,1311319100,21242147400,6260128200,(-24618559400),10744283900,3280579200,54940236700,337641200,46556978000,21242147400,29582949300]⟩,⟨[fr12,fr1,fr3,fr6,fr9,fr10,fr91,fr33,fr39,fr37,fr51,fr36,fr115,fr148,fr149],[3,784737000,14824690700,893766600,516169500,135653700,6420229800,6070945800,12141876600,1530152550,4973021500,10317124000,34928400,6420229800,11307669900]⟩,⟨[fr12,fr1,fr3,fr6,fr9,fr10,fr91,fr33,fr39,fr37,fr51,fr36,fr115,fr166,fr65],[3,784737000,14824690700,893766600,516169500,135653700,6420229800,6070945800,12141876600,1530152550,4973021500,10317124000,34928400,6420229800,11307669900]⟩,⟨[fr12,fr1,fr3,fr6,fr9,fr10,fr96,fr14,fr33,fr37,fr51,fr36,fr115,fr167,fr168],[3,784737000,7286244100,893766600,516169500,135653700,4887440100,10473463200,(-5236724100),1530152550,1203798200,6547900700,34928400,4887440100,11307669900]⟩]
private theorem frk12:FQ.allOk 14 frc12=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalE64At64x65_0:EvenRules53 64 ⟨1947423700,1649501500,-1548511500,554389700,725473000,1669505200,-770690900,0,261579000,5000,23285600,172056500,5000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  exact Int.not_lt.mp fun ζ=>FQ.f11 frk9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hK h.q.hs h.bi h.so h.pay.pos h.pay.pole.1 un erz
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 un hg ie hw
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 0 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d3x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.hc h.q.hv.2 h.bi h.pay.floor un lm high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 1 ζ h.q.hc h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x2 d4x3 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 2 ζ h.q.he.2 h.q.ha h.bi h.pay.pole.1 un cm lm high.eq d0x0 d2x0 d3x0 d4x1 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d4x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d2x0 d2x1
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 3 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 un hg ie high.eq d2x0 d3x0
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos av hg high.eq d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos un hg d2x0 d3x0 d5x0
      ·rcases step53 k (38) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos un ut hg ie d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 un ie high.eq d1x0 d2x0 d4x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d4x1 d5x0
       ·rcases step53 r (52) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 1 h.q.hv.1 h.b0 h.so hg ie high.eq d2x0 d3x0 d4x1 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 3 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un hg d2x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk10 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un hg d2x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 h.pay.floor un hg high.eq d2x0 d4x2
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 2 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d2x0 d4x0 d5x0
       ·rcases splitGap53 h.modT (by decide) (5) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 0 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor ay ie lm high.eq d1x0 d3x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ay ie lm high.eq d1x0 d4x0 d5x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 2 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ya ie high.eq high.w5 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 p (47) with d6x0|d6x0
        ·rcases step53 a (6) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 7 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ie high.eq d1x0 d2x0 d3x1 d5x0 d6x0 d7x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 8 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ie high.eq high.w5 d1x0 d2x0 d3x1 d6x0 d8x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d7x0
         ·rcases step53 w (88) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ie high.eq d1x0 d3x1 d5x0 d7x0 d8x0
          ·rcases step53 T (20) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ie high.eq high.w5 d1x0 d2x0 d3x1 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ie high.eq high.w5 d1x0 d7x0 d8x0 d9x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d3x3 d4x0 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d5x1 d6x0
        ·rcases step53 p (189) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 13 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d5x3 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x0 d3x1 d4x0 d5x1 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d5x2 d5x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 16 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ie high.eq d0x0 d1x0 d2x0 d3x3 d4x0 d4x1
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 3 h.q.hi high.eq d0x0 d1x0 d3x1 d3x2 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d5x2 d5x3
       ·rcases step53 a (18) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (25) with d8x0|d8x0
          ·rcases step53 a (14) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (24) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·rcases step53 a (7) with d13x0|d13x0
               ·rcases step53 r (46) with d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (22) with d16x0|d16x0
                  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 3 h.q.hi ay high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d12x0 d17x0
                   ·rcases step53 k (53) with d18x0|d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 4 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d4x0 d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 3 ζ h.q.hc h.bi h.pay.pole.1 un ya hg high.eq high.w5 d3x1 d4x0 d5x3 d16x0 d17x0 d18x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 4 h.q.hi ay high.eq d1x0 d2x0 d3x1 d4x0 d12x0 d15x0 d16x0
                 ·rcases step53 p (141) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (22) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 h.q.he.2 ya hg high.eq high.w5 d3x1 d4x0 d15x0 d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.hi d3x1 d4x0 d14x0 d17x0
                  ·rcases splitGap53 h.q.hp (by decide) (22) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 h.q.he.2 ya hg high.eq high.w5 d3x1 d4x0 d15x0 d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.hi d3x1 d4x0 d14x0 d17x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 high.eq d1x0 d2x0 d12x0 d13x0 d14x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 ay d13x0 d14x0
                ·rcases step53 e (0) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d3x1 d4x0 d15x0
                 ·rcases step53 b (0) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 18 ζ h.q.hc h.pay.pole.1 un high.eq high.w5 d1x0 d2x0 d3x1 d4x0 d5x3 d12x0 d15x0 d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 h.q.he.2 h.bi d3x1 d4x0 d16x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 19 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq high.w5 d1x0 d3x1 d4x0 d5x3 d11x0 d12x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x0 d5x3 d10x0 d11x0
            ·rcases step53 r (50) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 h.q.he.2 ya hg high.eq high.w5 d3x1 d4x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 20 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x0 d4x0 d5x3 d8x0 d9x0 d11x0
           ·rcases step53 k (54) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.he.2 high.eq high.w5 d1x0 d2x0 d3x1 d4x0 d9x0 d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 i (0) with d12x0|d12x0
              ·rcases step53 p (74) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 5 h.q.he.2 high.eq high.w5 d1x0 d4x0 d5x3 d8x0 d10x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 21 ζ h.q.hc h.pay.pole.1 un hg high.eq high.w5 d2x0 d4x0 d8x0 d9x0 d11x0 d12x0 d13x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 h.q.he.2 d3x1 d4x0 d12x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 h.q.he.2 h.bi d3x1 d4x0 d11x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x0 d5x3 d7x0 d8x0
         ·rcases step53 w (93) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya hg high.eq d2x0 d3x1 d4x0 d5x3 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 5 h.q.he.2 high.eq high.w5 d1x0 d3x1 d4x0 d6x0 d8x0
        ·rcases step53 p (52) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d3x1 d4x0 d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 i (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.pay.floor high.eq high.w5 d1x0 d2x0 d6x0 d7x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 h.q.he.2 d3x1 d4x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 h.q.he.2 h.bi d3x1 d4x0 d9x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d3x1 d4x0 d8x0
          ·rcases step53 k (55) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 22 ζ h.q.hc h.bi h.pay.pole.1 un high.eq high.w5 d1x0 d2x0 d4x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 23 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 h.pay.floor un high.eq high.w5 d1x0 d4x0 d6x0 d8x0 d9x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 6 h.q.hi high.eq high.w2 d0x0 d1x0 d3x2 d4x0 d4x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 24 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ie lm high.eq high.w5 d1x0 d2x0 d3x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 24 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ie lm high.eq high.w5 d1x0 d2x0 d3x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 25 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 26 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 27 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un cm lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
