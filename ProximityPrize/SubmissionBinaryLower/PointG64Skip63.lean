import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18090258 (.sub (.v 0) (.v 1))) (.mul 17667696 (.v 1))) (.mul (-16594514) (.v 2))) (.mul 3775133 (.v 3))) (.mul 9936409 (.sub (.v 4) (.v 5)))) (.mul (-13710942) (.v 6))) (.mul (-4435557) (.sub (.v 7) (.v 5)))) (.mul 1423834 (.v 8))) (.mul 249455 (.v 9))) (.mul 1593169 (.v 10))) (.mul 196361 (.v 11))) (.mul 352124 (.v 12))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.mul (-2) (.k 64)) (.v 11)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr17:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr18:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr19:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr20:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 13)
private noncomputable def fr21:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr22:FQ.R:=.le (.mul (-4) (.k 64)) (.v 12)
private noncomputable def fr23:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr26:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 13)) (.v 6)) (.v 9)
private noncomputable def fr27:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr28:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr29:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 13)
private noncomputable def fr30:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 13))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr31:FQ.R:=.le (.v 13) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr32:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr33:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul 2 (.v 7)))
private noncomputable def fr34:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr35:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr36:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr37:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.v 13) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr38:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr39:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 13))
private noncomputable def fr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr41:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 13)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr42:FQ.R:=.le (.v 9) (.k 219)
private noncomputable def fr43:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr44:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr45:FQ.R:=.le (.v 13) (.k 3)
private noncomputable def fr46:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 13)
private noncomputable def fr47:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr48:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr49:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 64)
private noncomputable def fr50:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 40 (.v 3))) (.mul 10 (.v 7))) (.k 2)) (.mul 3 (.add (.add (.v 6) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr51:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr52:FQ.R:=.le (.v 6) (.k 219)
private noncomputable def fr53:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr54:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr55:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr56:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 9)
private noncomputable def fr57:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 13)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr58:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr59:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr60:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr61:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr62:FQ.R:=.le (.mul (-8) (.k 64)) (.v 12)
private noncomputable def fr63:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr64:FQ.R:=.le (.mul (-12) (.k 64)) (.v 12)
private noncomputable def fr65:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr66:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr67:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr68:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr69:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18090258 (.sub (.v 0) (.v 1))) (.mul 17667696 (.v 1))) (.mul (-16594514) (.v 2))) (.mul 3775133 (.v 3))) (.mul 9936409 (.sub (.v 4) (.v 5)))) (.mul (-13710942) (.v 6))) (.mul (-4435557) (.sub (.v 7) (.v 5)))) (.mul 1423834 (.v 8))) (.mul 16717046 (.v 6))) (.mul 249455 (.v 9))) (.mul 1593169 (.v 10))) (.mul (-3758147) (.v 13))) (.mul 196361 (.v 11))) (.mul 352124 (.v 12))) (.k 0)
private noncomputable def fr70:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr71:FQ.R:=.le (.sub (.v 13) (.k 64)) (.v 8)
private noncomputable def fr72:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fr73:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr74:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fr75:FQ.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def fr76:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18090258 (.sub (.v 0) (.v 1))) (.mul 17667696 (.v 1))) (.mul (-16594514) (.v 2))) (.mul 3775133 (.v 3))) (.mul 9936409 (.sub (.v 4) (.v 5)))) (.mul (-13710942) (.v 6))) (.mul (-4435557) (.sub (.v 7) (.v 5)))) (.mul 1423834 (.v 8))) (.mul 16717046 (.v 6))) (.mul 249455 (.v 9))) (.mul 1593169 (.v 10))) (.mul (-3758147) (.v 14))) (.mul 196361 (.v 11))) (.mul 352124 (.v 12))) (.k 0)
private noncomputable def fr77:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr78:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 8)
private noncomputable def fr79:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fr80:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr81:FQ.R:=.le (.add (.mul 2 (.v 14)) (.v 13)) (.add (.v 7) (.v 4))
private noncomputable def fr82:FQ.R:=.le (.v 13) (.v 4)
private noncomputable def fr83:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr84:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr85:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr86:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr87:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 12)
private noncomputable def fr88:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr89:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr90:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr91:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr92:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr93:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def fr94:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def fr95:FQ.R:=.le (.mul (-5) (.k 64)) (.v 12)
private noncomputable def fr96:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 13) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fr97:FQ.R:=.le (.v 14) (.k 64)
private noncomputable def fr98:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fr99:FQ.R:=.le (.v 15) (.mul 2 (.k 64))
private noncomputable def fr100:FQ.R:=.le (.mul 2 (.k 64)) (.v 12)
private noncomputable def fr101:FQ.R:=.le (.v 14) (.mul 2 (.k 64))
private noncomputable def fr102:FQ.R:=.le (.v 15) (.mul 3 (.k 64))
private noncomputable def fr103:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr104:FQ.R:=.le (.mul 9 (.k 64)) (.v 12)
private noncomputable def fr105:FQ.R:=.le (.v 14) (.mul 3 (.k 64))
private noncomputable def fr106:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr107:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr108:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr109:FQ.R:=.eq (.v 13) (.k 64)
private noncomputable def fr110:FQ.R:=.le (.mul 3 (.k 64)) (.v 11)
private noncomputable def fr111:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 64))) (.v 11)
private noncomputable def fr112:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def fr113:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 15))) (.v 12)
private noncomputable def fr114:FQ.R:=.le (.sub (.v 14) (.mul 2 (.k 64))) (.v 11)
private noncomputable def fr115:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 14))) (.v 12)
private noncomputable def fr116:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr117:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr118:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr119:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr120:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr121:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr122:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr123:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 13)) (.v 4))
private noncomputable def fr124:FQ.R:=.le (.mul (-9) (.k 64)) (.v 12)
private noncomputable def fr125:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr126:FQ.R:=.le (.mul (-6) (.k 64)) (.v 12)
private noncomputable def fr127:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def fr128:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr129:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr130:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 64))
private noncomputable def fr131:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def fr132:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def fr133:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr134:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr135:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def fr136:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr137:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def fr138:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr139:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fr140:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 4 (.k 64))
private noncomputable def fr141:FQ.R:=.le (.v 3) (.k 37)
private noncomputable def fr142:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 13)) (.v 0))
private noncomputable def fr143:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr144:FQ.R:=.le (.mul (-3) (.k 64)) (.v 12)
private noncomputable def fr145:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr146:FQ.R:=.le (.add (.k 37) (.k 1)) (.v 3)
private noncomputable def fr147:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr148:FQ.R:=.le (.v 3) (.k 38)
private noncomputable def fr149:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 3)
private noncomputable def fr150:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def fr151:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr152:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr153:FQ.R:=.le (.mul 0 (.k 64)) (.v 12)
private noncomputable def fr154:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr155:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr156:FQ.R:=.eq (.v 14) (.k 64)
private noncomputable def fr157:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr158:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr159:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr160:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr161:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr162:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fr163:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 9) (.v 0))) (.v 5))
private noncomputable def fr164:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 10)) (.v 9)) (.v 3))
private noncomputable def fr165:FQ.R:=.eq (.v 10) (.k 64)
private noncomputable def fr166:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6)))
private noncomputable def fr167:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 9)) (.v 5))) (.mul 18 (.v 8))) (.mul 10 (.v 4))) (.v 7)
private noncomputable def fr168:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul 2 (.k 21))
private noncomputable def fr169:FQ.R:=.le (.v 8) (.k 49)
private noncomputable def fr170:FQ.R:=.le (.v 7) (.k 149)
private noncomputable def fr171:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr172:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr173:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr174:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr175:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr176:FQ.R:=.le (.v 2) (.k 68)
private noncomputable def fr177:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr178:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 4))
private noncomputable def fr179:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 9)) (.v 8)) (.v 2))
private noncomputable def fr180:FQ.R:=.eq (.v 9) (.k 64)
private noncomputable def fr181:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 5)))
private noncomputable def fr182:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 18 (.v 7))) (.mul 10 (.v 3))) (.v 6)
private noncomputable def fr183:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul 2 (.k 21))
private noncomputable def fr184:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 2)
private noncomputable def fr185:FQ.R:=.le (.v 7) (.k 49)
private noncomputable def fr186:FQ.R:=.le (.v 6) (.k 204)
private noncomputable def fr187:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr188:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr189:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr190:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def fr191:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr192:FQ.R:=.le (.v 1) (.k 69)
private noncomputable def fr193:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 64))
private noncomputable def fr194:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr195:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr196:FQ.R:=.le (.v 10) (.k 49)
private noncomputable def fr197:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr198:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fr199:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 3)
private noncomputable def fr200:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr201:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr202:FQ.R:=.le (.add (.k 49) (.k 1)) (.v 1)
private noncomputable def fr203:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 12))
private noncomputable def fr204:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 6)) (.v 3)) (.v 5)
private noncomputable def fr205:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 2))
private noncomputable def fr206:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr207:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.mul 7 (.k 64))
private noncomputable def fr208:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 1)
private noncomputable def fr209:FQ.R:=.le (.v 5) (.k 155)
private noncomputable def fr210:FQ.R:=.le (.mul 4 (.add (.k 12) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr211:FQ.R:=.le (.add (.k 155) (.k 1)) (.v 9)
private noncomputable def fr212:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr213:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr214:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 8)))
private noncomputable def fr215:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr216:FQ.R:=.le (.v 2) (.k 69)
private noncomputable def fr217:FQ.R:=.le (.sub (.v 6) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr218:FQ.R:=.le (.sub (.v 4) (.v 6)) (.v 4)
private noncomputable def fr219:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr220:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr221:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def fr222:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr223:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def fr224:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr225:FQ.R:=.le (.v 9) (.k 176)
private noncomputable def fr226:FQ.R:=.le (.add (.k 176) (.k 1)) (.v 9)
private noncomputable def fr227:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr228:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def fr229:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr230:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 11))
private noncomputable def fr231:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fr232:FQ.R:=.le (.v 1) (.k 49)
private noncomputable def fr233:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr234:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 4)) (.v 6)
private noncomputable def fr235:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 3))
private noncomputable def fr236:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 8)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr237:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def fr238:FQ.R:=.le (.v 6) (.k 138)
private noncomputable def fr239:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr240:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fr241:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 2)
private noncomputable def fr242:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr243:FQ.R:=.le (.add (.k 49) (.k 1)) (.v 10)
private noncomputable def fr244:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr245:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 1))
private noncomputable def fr246:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 7 (.k 64))
private noncomputable def fr247:FQ.R:=.le (.k 3) (.v 3)
private noncomputable def fr248:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 0)
private noncomputable def fr249:FQ.R:=.le (.v 1) (.k 44)
private noncomputable def fr250:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr251:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr252:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13))
private noncomputable def fr253:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)))) (.mul 2 (.v 9))
private noncomputable def fr254:FQ.R:=.le (.v 9) (.k 514)
private noncomputable def fr255:FQ.R:=.le (.add (.k 514) (.k 1)) (.v 9)
private noncomputable def fr256:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr257:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr258:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 15)))
private noncomputable def fr259:FQ.R:=.le (.sub (.v 13) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr260:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 13))
private noncomputable def fr261:FQ.R:=.le (.v 9) (.k 504)
private noncomputable def fr262:FQ.R:=.le (.add (.k 504) (.k 1)) (.v 9)
private noncomputable def fr263:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr264:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr265:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 7 (.k 64))
private noncomputable def fr266:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 7)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr267:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 7))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def fr268:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 2)
private noncomputable def fr269:FQ.R:=.le (.v 6) (.k 514)
private noncomputable def fr270:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr271:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr272:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 13)
private noncomputable def fr273:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr274:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr275:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def fr276:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.k 0)
private noncomputable def fr277:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr278:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr279:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr280:FQ.R:=.eq (.v 14) (.mul 2 (.k 64))
private noncomputable def fr281:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr282:FQ.R:=.eq (.v 14) (.mul 3 (.k 64))
private noncomputable def fr283:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr284:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def fr285:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 64))
private noncomputable def fr286:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr287:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr288:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17947153 (.sub (.v 0) (.v 1))) (.mul 17715423 (.v 1))) (.mul (-16639665) (.v 2))) (.mul 3726858 (.v 3))) (.mul 10021839 (.sub (.v 4) (.v 5)))) (.mul (-13748097) (.v 6))) (.mul (-4268827) (.sub (.v 7) (.v 5)))) (.mul 1024605 (.v 8))) (.mul 250130 (.v 9))) (.mul 1592923 (.v 10))) (.mul 193186 (.v 11))) (.mul 351274 (.v 12))) (.k 0)
private noncomputable def fr289:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr290:FQ.R:=.le (.sub (.v 13) (.v 14)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr291:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 14)))
private noncomputable def fr292:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17947153 (.sub (.v 0) (.v 1))) (.mul 17715423 (.v 1))) (.mul (-16639665) (.v 2))) (.mul 3726858 (.v 3))) (.mul 10021839 (.sub (.v 4) (.v 5)))) (.mul (-13748097) (.v 6))) (.mul (-4268827) (.sub (.v 7) (.v 5)))) (.mul 1024605 (.v 8))) (.mul 50 (.v 6))) (.mul 250130 (.v 9))) (.mul 1592923 (.v 10))) (.mul (-3740979) (.v 13))) (.mul 193186 (.v 11))) (.mul 351274 (.v 12))) (.k 0)
private noncomputable def fr293:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17947153 (.sub (.v 0) (.v 1))) (.mul 17715423 (.v 1))) (.mul (-16639665) (.v 2))) (.mul 3726858 (.v 3))) (.mul 10021839 (.sub (.v 4) (.v 5)))) (.mul (-13748097) (.v 6))) (.mul (-4268827) (.sub (.v 7) (.v 5)))) (.mul 1024605 (.v 8))) (.mul 50 (.v 6))) (.mul 250130 (.v 9))) (.mul 1592923 (.v 10))) (.mul (-3740979) (.v 14))) (.mul 193186 (.v 11))) (.mul 351274 (.v 12))) (.k 0)
private noncomputable def fr294:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr295:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr296:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr297:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def fr298:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr299:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr300:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr301:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 28))
private noncomputable def fr302:FQ.R:=.le (.mul 2 (.add (.k 28) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr303:FQ.R:=.le (.v 4) (.k 51)
private noncomputable def fr304:FQ.R:=.le (.add (.k 51) (.k 1)) (.v 4)
private noncomputable def fr305:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr306:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 12))
private noncomputable def fr307:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 5))
private noncomputable def fr308:FQ.R:=.le (.v 7) (.k 167)
private noncomputable def fr309:FQ.R:=.le (.v 9) (.k 1)
private noncomputable def fr310:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr311:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fr312:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 12))
private noncomputable def fr313:FQ.R:=.le (.v 9) (.k 167)
private noncomputable def fr314:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr315:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr316:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr317:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr318:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def fr319:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fr320:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr321:FQ.R:=.le (.v 0) (.k 69)
private noncomputable def fr322:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 1)
private noncomputable def fr323:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr324:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def fr325:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def fr326:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr327:FQ.R:=.eq (.v 5) (.mul 3 (.k 64))
private noncomputable def fr328:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 63))
private noncomputable def fr329:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr330:FQ.R:=.eq (.v 13) (.mul 3 (.k 64))
private noncomputable def fr331:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 8))
private noncomputable def fr332:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def fr333:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def fr334:FQ.R:=.le (.v 7) (.k 256)
private noncomputable def fr335:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 9)))
private noncomputable def fr336:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr337:FQ.R:=.eq (.v 8) (.mul 3 (.k 64))
private noncomputable def fr338:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 16 (.k 64))
private noncomputable def fr339:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr340:FQ.R:=.le (.sub (.v 7) (.v 9)) (.mul 2 (.k 0))
private noncomputable def fr341:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr342:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 6)
private noncomputable def fr343:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 7)))
private noncomputable def fr344:FQ.R:=.le (.sub (.v 5) (.v 7)) (.mul 2 (.k 0))
private noncomputable def fr345:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr346:FQ.R:=.le (.sub (.v 6) (.v 8)) (.v 6)
private noncomputable def fr347:FQ.R:=.eq (.v 7) (.mul 3 (.k 64))
private noncomputable def fr348:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 16 (.k 64))
private noncomputable def fr349:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 6) (.v 8))
private noncomputable def fr350:FQ.R:=.le (.v 3) (.k 128)
private noncomputable def fr351:FQ.R:=.le (.sub (.v 13) (.v 15)) (.v 13)
private noncomputable def fr352:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 13) (.v 15))
private noncomputable def fr353:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
private noncomputable def fr354:FQ.R:=.eq (.v 6) (.mul 3 (.k 64))
private noncomputable def fr355:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 64))
private noncomputable def fr356:FQ.R:=.le (.mul 2 (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr58,fr59],[1,1]⟩,⟨[fr59,fr58],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr58,fr202,fr203],[2,1,1]⟩,⟨[fr231,fr232,fr233],[2,1,1]⟩,⟨[fr298,fr59,fr299],[1,1,1]⟩,⟨[fr310,fr311,fr299],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr244,fr245,fr246,fr247,fr248,fr249],[8,(-4),1,4,4,8]⟩,⟨[fr177,fr244,fr315,fr316,fr317,fr318],[2,2,(-1),1,1,4]⟩,⟨[fr245,fr319,fr320,fr321,fr295,fr322],[4,8,1,4,4,8]⟩]
private theorem frk2:FQ.allOk 5 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr77,fr48,fr24,fr158,fr159,fr160,fr161],[3,2,3,4,1,1,6]⟩,⟨[fr212,fr77,fr48,fr158,fr160,fr191,fr213],[5,3,3,4,1,6,3]⟩,⟨[fr239,fr240,fr190,fr192,fr241,fr242,fr58],[4,16,5,20,4,8,20]⟩,⟨[fr212,fr2,fr256,fr274,fr53,fr257],[2,1,1,1,(-3),1]⟩,⟨[fr212,fr77,fr48,fr24,fr158,fr160,fr305],[5,3,3,3,4,1,6]⟩,⟨[fr212,fr77,fr48,fr158,fr160,fr213,fr191],[5,3,3,4,1,3,6]⟩,⟨[fr212,fr77,fr48,fr24,fr160,fr327,fr328],[5,3,3,3,1,(-4),6]⟩,⟨[fr212,fr77,fr48,fr160,fr327,fr213,fr355],[5,3,3,1,(-4),3,6]⟩]
private theorem frk3:FQ.allOk 6 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr16,fr77,fr128,fr129,fr130,fr131,fr132,fr133],[28,4,4,12,(-1),4,12,12]⟩,⟨[fr187,fr188,fr189,fr190,fr191,fr184,fr58,fr192],[4,12,8,3,4,4,12,12]⟩,⟨[fr77,fr218,fr158,fr159,fr160,fr219,fr220,fr221],[3,3,4,3,1,2,3,8]⟩,⟨[fr77,fr171,fr227,fr189,fr175,fr216,fr228,fr229],[20,20,4,16,5,20,4,12]⟩,⟨[fr77,fr48,fr171,fr227,fr189,fr175,fr228,fr176],[20,12,8,4,16,5,4,20]⟩,⟨[fr77,fr48,fr6,fr250,fr187,fr188,fr251,fr161],[3,3,5,6,1,(-1),1,9]⟩,⟨[fr212,fr48,fr250,fr188,fr256,fr191,fr53,fr257],[3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[fr77,fr48,fr171,fr227,fr189,fr175,fr215,fr176],[20,8,12,4,16,5,4,20]⟩,⟨[fr177,fr187,fr188,fr189,fr190,fr58,fr192],[4,4,12,8,3,12,12]⟩,⟨[fr212,fr48,fr188,fr256,fr354,fr53,fr257,fr355],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem frk4:FQ.allOk 7 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr24,fr48,fr49,fr50,fr51,fr52,fr53,fr54,fr55],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[fr16,fr28,fr15,fr77,fr116,fr117,fr118,fr119,fr120],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr16,fr28,fr15,fr77,fr116,fr117,fr118,fr119,fr121],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr16,fr28,fr15,fr77,fr116,fr117,fr119,fr140,fr141],[56,24,4,8,8,8,(-4),(-1),20]⟩,⟨[fr16,fr28,fr15,fr77,fr116,fr117,fr119,fr150,fr151],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr77,fr48,fr171,fr172,fr173,fr174,fr175,fr176],[12,8,4,4,12,8,3,12]⟩,⟨[fr204,fr205,fr206,fr174,fr207,fr191,fr208,fr209,fr58],[3,3,1,10,1,5,28,3,98]⟩,⟨[fr263,fr172,fr173,fr174,fr175,fr264,fr197,fr216],[14,4,12,8,3,6,6,12]⟩,⟨[fr177,fr204,fr205,fr206,fr174,fr190,fr208,fr209,fr58],[20,4,4,8,40,7,4,4,164]⟩,⟨[fr77,fr343,fr159,fr187,fr188,fr344,fr345],[3,1,3,1,2,1,2]⟩]
private theorem frk5:FQ.allOk 8 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr77,fr214,fr171,fr172,fr173,fr174,fr175,fr215,fr216,fr217],[3,1,3,1,4,4,1,2,4,1]⟩,⟨[fr77,fr48,fr234,fr171,fr235,fr236,fr237,fr175,fr228,fr238],[210,183,5,27,5,11,54,10,1,5]⟩,⟨[fr263,fr235,fr237,fr265,fr266,fr267,fr197,fr268,fr269,fr270],[336,76,152,23,8,8,168,412,16,164]⟩,⟨[fr77,fr48,fr234,fr171,fr235,fr236,fr237,fr175,fr215,fr238],[210,182,5,28,5,11,54,10,1,5]⟩,⟨[fr16,fr77,fr116,fr346,fr119,fr347,fr348,fr349,fr350,fr58],[32,8,8,4,(-4),(-8),(-1),4,20,24]⟩]
private theorem frk6:FQ.allOk 9 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr177,fr178,fr179,fr180,fr181,fr182,fr183,fr184,fr185,fr58,fr186],[30,55,180,140,30,3,70,40,54,165,3]⟩,⟨[fr16,fr77,fr128,fr335,fr336,fr337,fr338,fr339,fr340,fr341,fr342],[5,2,2,13,13,26,1,9,13,3,19]⟩]
private theorem frk7:FQ.allOk 10 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr77,fr48,fr24,fr162,fr163,fr164,fr165,fr166,fr167,fr168,fr169,fr170],[165,125,30,40,55,180,140,30,3,30,54,3]⟩,⟨[fr77,fr162,fr163,fr164,fr165,fr166,fr167,fr306,fr229,fr307,fr308,fr309],[315,315,105,480,540,80,8,144,208,170,8,125]⟩]
private theorem frk8:FQ.allOk 11 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[1,1423834,4042721,422562,249455,1593169,85967,5413685,86567,8210690,600,(-3774533),196361,352124]⟩,⟨[fr0,fr1,fr14,fr36,fr2,fr3,fr4,fr18,fr65,fr19,fr66,fr10,fr67,fr68],[4,5695336,785444,35635120,35033264,1690248,997820,6372676,9258056,19208648,23584704,22003408,5710921,1408496]⟩,⟨[fr288,fr1,fr2,fr3,fr70,fr4,fr5,fr6,fr7,fr8,fr9,fr11,fr12,fr13],[2,2049210,8582347,462860,600,500260,3185846,649495,10857729,648895,15989570,(-7452516),386372,702548]⟩,⟨[fr288,fr1,fr14,fr36,fr2,fr3,fr4,fr18,fr65,fr19,fr66,fr10,fr67,fr68],[4,4098420,772744,31861880,38997412,926920,1000520,6371692,10268664,23130508,21714076,23012048,5806551,1405096]⟩]
private theorem frk9:FQ.allOk 13 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr14,fr15,fr16,fr3,fr4,fr17,fr18,fr19,fr9,fr20,fr21,fr22,fr23],[4,5695336,785444,534262984,654586792,1690248,997820,9258056,6372676,435245248,142859800,11001704,(-25778541),1408496,11001704]⟩,⟨[fr0,fr1,fr14,fr15,fr16,fr24,fr25,fr3,fr26,fr19,fr8,fr9,fr21,fr22,fr27],[36,51258024,7068996,267380960,781223906,28044098,21725732,15212232,5794042,99871870,83083646,556293624,(-77427661),12676464,3186338]⟩,⟨[fr0,fr1,fr14,fr15,fr16,fr28,fr25,fr3,fr29,fr8,fr9,fr21,fr22,fr30,fr27],[108,153774072,21206988,459190640,2502200446,438672618,5384552,45636696,129321148,55269216,1807937880,(-255459151),38029392,5794042,9559014]⟩,⟨[fr0,fr1,fr14,fr2,fr3,fr31,fr5,fr6,fr32,fr19,fr8,fr21,fr22,fr30,fr33],[12,17086008,2356332,99251492,5070744,143430180,19118028,9657364,3516340,123466580,36075624,(-60902969),4225488,997820,158397480]⟩,⟨[fr0,fr1,fr14,fr15,fr2,fr16,fr24,fr3,fr31,fr18,fr9,fr21,fr22,fr34,fr35],[4,5695336,785444,10428142,1906504,49198464,2047008,1690248,4989100,11001704,62777360,(-8764233),1408496,4629028,498910]⟩,⟨[fr0,fr1,fr14,fr36,fr2,fr3,fr31,fr5,fr6,fr7,fr8,fr9,fr21,fr22,fr37],[4,5695336,785444,7481250,205764,1690248,14967300,6372676,10324468,11678940,10324468,22864560,(-8764233),1408496,498910]⟩,⟨[fr0,fr1,fr14,fr16,fr25,fr3,fr38,fr18,fr7,fr9,fr21,fr22,fr34,fr39,fr40],[4,5695336,785444,29251664,4800,1690248,2632654,10050852,1901704,47814860,(-8764233),1408496,3678176,7481250,498910]⟩,⟨[fr0,fr1,fr14,fr3,fr31,fr18,fr19,fr21,fr22,fr34,fr41,fr42,fr43,fr44,fr45],[116,165164744,22777876,49017192,2103155676,319049416,1426983492,(-436450417),40846384,134241812,32697156,36457532,497980132,1009389320,512616804]⟩,⟨[fr0,fr1,fr14,fr36,fr2,fr3,fr31,fr18,fr9,fr21,fr22,fr34,fr41,fr43,fr46],[4,5695336,785444,49441058,883000,1690248,45925404,11001704,2908160,(-8764233),1408496,4629028,498910,60561736,6012604]⟩,⟨[fr0,fr1,fr14,fr3,fr31,fr5,fr38,fr6,fr7,fr21,fr22,fr30,fr41,fr43,fr47],[236,336024824,46341196,99724632,334399300,375987884,976131936,851686704,2149887776,(-442258047),83101264,14966340,6986180,3916305304,2416532440]⟩,⟨[fr0,fr1,fr14,fr2,fr16,fr3,fr31,fr5,fr6,fr8,fr9,fr21,fr22,fr41,fr56],[4,5695336,785444,37826040,43309160,1690248,2560,6372676,22002128,22002768,32840840,(-3775453),1408496,32,997756]⟩,⟨[fr0,fr1,fr14,fr36,fr2,fr3,fr31,fr5,fr6,fr19,fr8,fr9,fr21,fr22,fr57],[4,5695336,785444,10882730,18461424,1690248,34923700,6372676,2047008,16554920,12025208,12886360,(-8764233),1408496,498910]⟩,⟨[fr0,fr1,fr14,fr2,fr3,fr31,fr18,fr32,fr60,fr19,fr8,fr61,fr62,fr34,fr33],[12,17086008,2356332,57343052,5070744,158397480,18620088,28461840,997820,158390280,6141024,(-60902969),4225488,23449740,158397480]⟩,⟨[fr0,fr1,fr14,fr15,fr2,fr16,fr24,fr3,fr31,fr18,fr9,fr61,fr62,fr34,fr35],[4,5695336,785444,10428142,1906504,49198464,2047008,1690248,4989100,11001704,62777360,(-8764233),1408496,4629028,498910]⟩,⟨[fr0,fr1,fr14,fr36,fr2,fr16,fr3,fr31,fr5,fr6,fr8,fr9,fr61,fr62,fr37],[4,5695336,785444,7481250,11884704,23357880,1690248,14967300,6372676,22003408,22003408,22864560,(-8764233),1408496,498910]⟩,⟨[fr0,fr1,fr14,fr16,fr25,fr3,fr38,fr18,fr7,fr9,fr61,fr62,fr34,fr39,fr40],[4,5695336,785444,29251664,4800,1690248,2632654,10050852,1901704,47814860,(-8764233),1408496,3678176,7481250,498910]⟩,⟨[fr0,fr1,fr14,fr36,fr2,fr3,fr31,fr5,fr6,fr19,fr8,fr9,fr61,fr62,fr41],[4,5695336,785444,904530,43406924,1690248,39912800,6372676,2047008,36511320,12025208,2908160,(-8764233),1408496,498910]⟩,⟨[fr0,fr1,fr14,fr36,fr2,fr3,fr31,fr5,fr6,fr19,fr8,fr9,fr61,fr62,fr57],[4,5695336,785444,10882730,18461424,1690248,34923700,6372676,2047008,16554920,12025208,12886360,(-8764233),1408496,498910]⟩,⟨[fr0,fr1,fr14,fr15,fr16,fr28,fr24,fr3,fr26,fr29,fr8,fr9,fr61,fr62,fr27],[36,51258024,7068996,134920492,737772442,99871870,60632696,15212232,5794042,21725732,50495048,556293624,(-77427661),12676464,3186338]⟩,⟨[fr0,fr1,fr14,fr15,fr16,fr3,fr26,fr17,fr60,fr19,fr8,fr9,fr20,fr63,fr64],[24,34172016,4712664,178363067,446686238,10141488,1207413,83107512,1593169,167481950,34015482,304720830,1207413,40997314,8450976]⟩,⟨[fr69,fr14,fr2,fr28,fr3,fr70,fr4,fr5,fr6,fr65,fr71,fr72,fr73,fr74,fr75],[1,196361,19710392,12748134,212493,210069,249455,1593169,2079631,7580483,1423834,9087529,3006104,352124,5710921]⟩,⟨[fr69,fr2,fr28,fr77,fr70,fr4,fr18,fr32,fr71,fr72,fr73,fr21,fr64,fr12,fr75],[12,59690792,3915712,27772016,32842760,2993460,19118028,27774168,17086008,169694212,36073248,5095981,4225488,2356332,98852984]⟩,⟨[fr69,fr14,fr2,fr28,fr77,fr70,fr4,fr18,fr32,fr71,fr73,fr82,fr21,fr64,fr83],[12,2356332,158543776,3915712,27772016,32842760,2993460,19118028,27774168,17086008,36073248,98852984,5095981,4225488,70841228]⟩,⟨[fr69,fr14,fr2,fr77,fr4,fr18,fr32,fr71,fr72,fr73,fr84,fr82,fr85,fr86,fr87],[2,392722,31897756,3260221,498910,3186338,4629028,2847668,8417356,12138620,4105345,13085982,2021067,1947638,704248]⟩,⟨[fr69,fr1,fr15,fr2,fr106,fr3,fr4,fr5,fr65,fr107,fr92,fr108,fr109,fr110,fr104],[18,25629012,54109872,145379127,4657755,7606116,4490190,28677042,49321374,24846981,23508172,102334282,67646646,3534498,6338232]⟩,⟨[fr69,fr1,fr14,fr16,fr77,fr70,fr4,fr5,fr109,fr125,fr126,fr131,fr133,fr132,fr134],[4,5695336,785444,30103320,22430096,24120344,997820,6372676,15032588,(-1594529),1408496,46123752,22003408,39518272,12024416]⟩,⟨[fr69,fr1,fr14,fr15,fr2,fr3,fr4,fr5,fr109,fr125,fr126,fr131,fr43,fr133,fr135],[4,5695336,785444,12024416,70670784,1690248,997820,6372676,15032588,4435557,1408496,22003408,66378056,22003408,32842760]⟩,⟨[fr69,fr1,fr16,fr77,fr70,fr4,fr5,fr73,fr109,fr143,fr93,fr144,fr147,fr133,fr148],[2,2847668,116810954,25752090,26597214,498910,3186338,43611126,7516294,(-4431525),392722,704248,37598918,11001704,63370262]⟩,⟨[fr69,fr1,fr2,fr77,fr70,fr4,fr5,fr73,fr109,fr143,fr93,fr144,fr147,fr133,fr149],[20,28476680,467243816,23898992,32350232,4989100,31863380,202489352,75162940,14090227,3927220,7042480,142367272,110017040,67163104]⟩,⟨[fr69,fr1,fr14,fr73,fr109,fr193,fr62,fr43,fr195,fr133,fr210,fr199,fr211,fr197,fr200],[4,5695336,785444,12024416,15032588,4435557,1408496,54353640,22003408,9258056,6372676,32842760,997820,1690248,84385448]⟩,⟨[fr69,fr1,fr14,fr3,fr109,fr193,fr62,fr43,fr194,fr195,fr133,fr210,fr199,fr211,fr201],[4,5695336,785444,72361032,15032588,4435557,1408496,66378056,12024416,34027824,9258056,6372676,32842760,997820,70670784]⟩,⟨[fr288,fr1,fr14,fr15,fr16,fr3,fr4,fr17,fr18,fr19,fr20,fr289,fr21,fr22,fr23],[2,2049210,386372,206196858,194660710,463460,500260,5134332,3185846,227940040,5753012,73521490,(-13369453),702548,5753012]⟩]
private theorem frk10:FQ.allOk 14 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr288,fr1,fr14,fr16,fr24,fr3,fr26,fr19,fr8,fr9,fr20,fr289,fr21,fr22,fr27],[18,18442890,3477348,127944431,37993659,4171140,2909417,45725027,43812493,147054194,10874032,105608456,(-38518925),6322932,1592923]⟩,⟨[fr288,fr1,fr14,fr16,fr3,fr6,fr19,fr8,fr9,fr20,fr289,fr21,fr22,fr30,fr27],[54,55328670,10432044,302369617,12513420,88309938,207001089,175592448,321362771,67535100,436625179,(-127194443),18968796,2909417,4778769]⟩,⟨[fr288,fr1,fr14,fr2,fr3,fr31,fr5,fr6,fr32,fr19,fr8,fr21,fr22,fr30,fr33],[12,12295260,2318232,99519116,2780760,140971620,19115076,9685816,680872,120954020,39020544,(-60180629),4215288,1000520,155979420]⟩,⟨[fr288,fr1,fr14,fr15,fr2,fr16,fr24,fr3,fr31,fr18,fr9,fr21,fr22,fr34,fr35],[2,2049210,386372,4753626,1430116,23716410,1500824,463460,2501300,5753012,30999170,(-4364729),702548,2567166,250130]⟩,⟨[fr288,fr1,fr14,fr36,fr2,fr3,fr31,fr5,fr6,fr7,fr8,fr9,fr21,fr22,fr37],[2,2049210,386372,3750750,577587,463460,7503900,3185846,5650895,5855129,5650895,10988770,(-4364729),702548,250130]⟩,⟨[fr288,fr1,fr14,fr16,fr25,fr3,fr18,fr7,fr8,fr9,fr21,fr22,fr34,fr39,fr40],[2,2049210,386372,16356326,2400,463460,3718996,1427716,1320158,23497670,(-4364729),702548,533150,3750750,250130]⟩,⟨[fr288,fr1,fr14,fr3,fr31,fr18,fr19,fr21,fr22,fr34,fr41,fr42,fr43,fr44,fr45],[58,59427090,11204788,13440340,1054423453,166837348,715425721,(-217967251),20373892,74447814,16392781,18278022,249674849,519817130,256999027]⟩,⟨[fr288,fr1,fr14,fr3,fr31,fr5,fr38,fr6,fr7,fr21,fr22,fr30,fr41,fr43,fr47],[118,120903390,22795948,27344140,167651900,187964914,489402372,398987858,1077843274,(-220001911),41450332,7503420,3502540,1963480470,1183543630]⟩,⟨[fr288,fr1,fr14,fr2,fr16,fr3,fr31,fr5,fr6,fr8,fr9,fr21,fr22,fr41,fr56],[2,2049210,386372,19438484,21712898,463460,1280,3185846,11505384,11505704,15990410,(-1863589),702548,16,500228]⟩,⟨[fr288,fr1,fr14,fr2,fr3,fr31,fr5,fr18,fr7,fr19,fr8,fr9,fr21,fr22,fr57],[2,2049210,386372,12458162,463460,17509100,2572306,613540,2727904,13755950,3775520,5986170,(-4364729),702548,250130]⟩,⟨[fr288,fr1,fr14,fr2,fr3,fr31,fr18,fr32,fr60,fr19,fr8,fr61,fr62,fr34,fr33],[12,12295260,2318232,57497276,2780760,155979420,18669312,25693872,1000520,155972220,9004944,(-60180629),4215288,23566716,155979420]⟩,⟨[fr288,fr1,fr14,fr15,fr2,fr16,fr24,fr3,fr31,fr18,fr9,fr61,fr62,fr34,fr35],[2,2049210,386372,4753626,1430116,23716410,1500824,463460,2501300,5753012,30999170,(-4364729),702548,2567166,250130]⟩,⟨[fr288,fr1,fr14,fr36,fr2,fr16,fr3,fr31,fr5,fr6,fr8,fr9,fr61,fr62,fr37],[2,2049210,386372,3750750,6432716,11710258,463460,7503900,3185846,11506024,11506024,10988770,(-4364729),702548,250130]⟩,⟨[fr288,fr1,fr14,fr16,fr25,fr3,fr38,fr18,fr7,fr9,fr61,fr62,fr34,fr39,fr40],[2,2049210,386372,13716010,2400,463460,1320158,5039154,1427716,23497670,(-4364729),702548,1853308,3750750,250130]⟩,⟨[fr288,fr1,fr14,fr2,fr3,fr31,fr5,fr6,fr7,fr19,fr8,fr9,fr61,fr62,fr41],[2,2049210,386372,22463362,463460,20010400,3185846,1274220,226604,18758550,6276820,983570,(-4364729),702548,250130]⟩,⟨[fr288,fr1,fr14,fr2,fr3,fr31,fr5,fr18,fr7,fr19,fr8,fr9,fr61,fr62,fr57],[2,2049210,386372,12458162,463460,17509100,2572306,613540,2727904,13755950,3775520,5986170,(-4364729),702548,250130]⟩,⟨[fr288,fr1,fr14,fr15,fr16,fr28,fr24,fr25,fr3,fr26,fr8,fr9,fr61,fr62,fr27],[18,18442890,3477348,81631493,382657471,45725027,16245595,10874032,4171140,2909417,43812493,274410714,(-38518925),6322932,1592923]⟩,⟨[fr288,fr1,fr14,fr16,fr3,fr26,fr17,fr60,fr19,fr8,fr9,fr20,fr289,fr63,fr64],[24,24590520,4636464,96256168,5561520,1224351,77090952,1592923,161851826,40048206,126829945,1224351,172885385,40739080,8430576]⟩,⟨[fr292,fr14,fr36,fr2,fr3,fr70,fr4,fr5,fr6,fr32,fr65,fr71,fr72,fr74,fr75],[1,193186,13748047,3966726,178191,53539,250130,1592923,18507565,16425509,7835068,1024605,8896728,351274,5806551]⟩,⟨[fr292,fr36,fr2,fr77,fr70,fr4,fr5,fr6,fr32,fr71,fr72,fr21,fr64,fr12,fr75],[3,41244141,4599683,7300495,7995685,750390,4778769,677219,17936255,3073815,42360320,1202699,1053822,579558,25254721]⟩,⟨[fr292,fr14,fr36,fr2,fr77,fr70,fr4,fr18,fr32,fr71,fr73,fr82,fr21,fr64,fr83],[3,579558,51478898,40089161,7300495,7995685,750390,4778769,7701498,3073815,10234757,25254721,1202699,1053822,17105599]⟩,⟨[fr292,fr14,fr36,fr2,fr77,fr70,fr4,fr5,fr6,fr32,fr71,fr82,fr85,fr86,fr87],[3,579558,24138542,29854404,7300495,7995685,750390,4778769,677219,17936255,3073815,8149122,17105599,1958767,1053822]⟩,⟨[fr292,fr1,fr16,fr77,fr70,fr4,fr5,fr6,fr7,fr294,fr109,fr110,fr104,fr295,fr58],[1,1024605,15340475,7763305,7995035,250130,1592923,7995035,13748047,(-3726208),3740979,193186,351274,15989420,19785999]⟩,⟨[fr292,fr1,fr36,fr77,fr70,fr4,fr5,fr38,fr294,fr109,fr110,fr104,fr43,fr133,fr200],[3,3073815,15989420,7300495,7995685,750390,4778769,25254721,4810796,11222937,579558,1053822,17936255,17259036,29854404]⟩,⟨[fr292,fr1,fr36,fr3,fr4,fr65,fr294,fr109,fr110,fr104,fr43,fr295,fr296,fr136,fr297],[1,1024605,13748047,231730,250130,11962411,4268827,3740979,193186,351274,16639665,3966726,6209399,1592923,5753012]⟩,⟨[fr292,fr1,fr36,fr2,fr3,fr4,fr5,fr7,fr294,fr109,fr110,fr104,fr43,fr242],[1,1024605,7995035,11962411,231730,250130,1592923,5753012,4268827,3740979,193186,351274,16639665,7995685]⟩,⟨[fr292,fr1,fr36,fr2,fr77,fr70,fr4,fr5,fr92,fr109,fr110,fr104,fr138,fr133,fr300],[3,3073815,15989420,29854404,4895097,5590287,750390,4778769,2405398,11222937,579558,1053822,17936255,17259036,25254721]⟩,⟨[fr292,fr1,fr14,fr36,fr2,fr77,fr70,fr4,fr5,fr6,fr32,fr109,fr125,fr126,fr302],[3,3073815,579558,15989420,29854404,7300495,7995685,750390,4778769,677219,17936255,11222937,1202699,1053822,25254721]⟩,⟨[fr292,fr1,fr14,fr36,fr109,fr193,fr62,fr43,fr210,fr314,fr133,fr199,fr211,fr197,fr200],[4,4098420,772744,31980140,14963916,4268827,1405096,66558660,6371692,23012048,10268664,31982740,1000520,926920,71788612]⟩,⟨[fr292,fr1,fr14,fr36,fr3,fr109,fr193,fr62,fr43,fr210,fr314,fr133,fr199,fr211,fr201],[4,4098420,772744,31980140,71788612,14963916,4268827,1405096,66558660,6371692,23012048,10268664,31982740,1000520,70861692]⟩,⟨[fr292,fr2,fr16,fr3,fr4,fr5,fr278,fr330,fr331,fr144,fr285,fr93,fr133,fr329,fr332],[2,19439476,30686150,463460,500260,3185846,15991370,6115818,683070,702548,(-1863429),386372,11506024,27496094,31981440]⟩,⟨[fr292,fr36,fr77,fr70,fr4,fr5,fr330,fr331,fr144,fr285,fr93,fr133,fr329,fr43,fr200],[3,15989420,7300495,7995685,750390,4778769,9173727,1024605,1053822,1202699,579558,17259036,25254721,17936255,29854404]⟩]
private theorem frk11:FQ.allOk 14 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr292,fr36,fr2,fr77,fr70,fr4,fr32,fr330,fr331,fr144,fr285,fr93,fr296,fr136,fr356],[3,15989420,29854404,7300495,7995685,750390,17936255,9173727,1024605,1053822,1202699,579558,677219,4778769,25254721]⟩]
private theorem frk12:FQ.allOk 14 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr76,fr14,fr15,fr2,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr78,fr79,fr80,fr74,fr81],[60,11781660,180366240,296215128,166613336,186541912,237713064,263066784,14967300,95590140,110017040,85430040,453059124,11524077,21127440,296558952]⟩,⟨[fr76,fr15,fr2,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr78,fr79,fr21,fr64,fr12,fr81],[60,180366240,296215128,166613336,186541912,237713064,263066784,14967300,95590140,110017040,85430040,453059124,74906397,21127440,11781660,296558952]⟩,⟨[fr76,fr14,fr2,fr28,fr3,fr26,fr18,fr32,fr29,fr78,fr73,fr88,fr85,fr89,fr90,fr22],[4,785444,98854004,37418528,1690248,997820,6372676,6264596,997820,5695336,21697112,9337252,8674876,44816600,5770773,1408496]⟩,⟨[fr76,fr14,fr2,fr28,fr3,fr26,fr18,fr32,fr29,fr78,fr73,fr88,fr85,fr89,fr91,fr64],[4,785444,98854004,37418528,1690248,997820,6372676,6264596,997820,5695336,21697112,9337252,8674876,44816600,5770773,1408496]⟩,⟨[fr69,fr1,fr2,fr28,fr77,fr70,fr4,fr18,fr32,fr72,fr73,fr92,fr93,fr97,fr95,fr98],[6,8543004,29845396,1957856,8790027,11325399,1496730,9559014,13887084,76304102,18036624,5095981,1178166,24713246,2112744,24713246]⟩,⟨[fr69,fr1,fr2,fr28,fr77,fr70,fr4,fr18,fr32,fr72,fr73,fr92,fr101,fr12,fr100,fr98],[6,8543004,29845396,1957856,8790027,11325399,1496730,9559014,13887084,76304102,18036624,5095981,24713246,1178166,2112744,24713246]⟩,⟨[fr69,fr1,fr2,fr28,fr77,fr70,fr4,fr18,fr32,fr72,fr73,fr92,fr105,fr103,fr104,fr98],[6,8543004,29845396,1957856,8790027,11325399,1496730,9559014,13887084,76304102,18036624,5095981,24713246,1178166,2112744,24713246]⟩,⟨[fr69,fr15,fr2,fr77,fr70,fr4,fr5,fr18,fr65,fr71,fr92,fr108,fr114,fr83,fr115,fr98],[6,18036624,44244612,63570,2598942,1496730,1782915,7776099,17452914,8543004,8004800,28576058,1178166,16059714,2112744,7516398]⟩,⟨[fr76,fr1,fr14,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr79,fr73,fr122,fr123,fr61,fr124],[12,17086008,2356332,196484280,53194428,79314704,84385448,2993460,19118028,22003408,105297908,36073248,79430228,(-75197836),30867325,4225488]⟩,⟨[fr76,fr1,fr14,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr79,fr73,fr123,fr125,fr126,fr127],[12,17086008,2356332,196484280,132624656,79314704,84385448,2993460,19118028,22003408,264158364,36073248,(-154628064),30867325,4225488,158860456]⟩,⟨[fr76,fr1,fr14,fr15,fr2,fr16,fr77,fr70,fr4,fr17,fr79,fr123,fr125,fr126,fr136,fr137],[20,28476680,3927220,60122080,98738376,18865432,79237688,87688928,4989100,110017040,122543028,(-98852984),24968799,7042480,31863380,98852984]⟩,⟨[fr76,fr1,fr14,fr2,fr77,fr70,fr4,fr5,fr79,fr73,fr123,fr125,fr126,fr138,fr139,fr133],[20,28476680,3927220,158860456,79237688,87688928,4989100,31863380,122543028,60122080,(-98852984),24968799,7042480,(-78987512),(-98852984),110017040]⟩,⟨[fr76,fr1,fr16,fr25,fr77,fr4,fr5,fr29,fr79,fr142,fr123,fr143,fr93,fr144,fr145,fr146],[12,17086008,39952336,29038328,103470804,2993460,19118028,22003408,165527256,54270774,(-105312510),26067105,2356332,4225488,90344022,41028468]⟩,⟨[fr76,fr1,fr15,fr2,fr16,fr77,fr70,fr4,fr17,fr79,fr123,fr143,fr93,fr144,fr136,fr137],[20,28476680,60122080,98738376,18865432,79237688,87688928,4989100,110017040,122543028,(-98852984),24968799,3927220,7042480,31863380,98852984]⟩,⟨[fr76,fr1,fr2,fr16,fr77,fr4,fr18,fr29,fr79,fr142,fr123,fr152,fr12,fr153,fr154,fr155],[12,17086008,1510424,25696560,102715592,2993460,19118028,9258056,81204684,53893168,(-63151224),15621185,2356332,4225488,89966416,83567360]⟩,⟨[fr76,fr1,fr15,fr2,fr77,fr70,fr4,fr18,fr29,fr73,fr123,fr156,fr152,fr12,fr153,fr157],[36,51258024,220005424,466373272,92574104,107786336,8980380,57354084,27774168,138482992,(-27774168),79744956,19916971,7068996,12676464,250268672]⟩,⟨[fr76,fr1,fr14,fr2,fr25,fr156,fr193,fr62,fr27,fr43,fr194,fr195,fr133,fr196,fr197,fr198],[4,5695336,785444,72361032,4989100,15032588,9424657,1408496,997820,66378056,17013516,19060524,12025208,11588084,1690248,92711960]⟩,⟨[fr76,fr1,fr14,fr73,fr123,fr156,fr193,fr62,fr27,fr43,fr195,fr133,fr196,fr199,fr197,fr200],[2,2847668,392722,8506758,2494550,12505394,4088691,704248,498910,24682270,6012604,6012604,5794042,43861430,845124,44687274]⟩,⟨[fr76,fr1,fr14,fr3,fr123,fr156,fr193,fr62,fr27,fr43,fr194,fr195,fr133,fr196,fr199,fr201],[2,2847668,392722,36180516,2494550,12505394,4088691,704248,498910,33189028,8506758,14519362,6012604,5794042,43861430,35335392]⟩,⟨[fr76,fr1,fr14,fr26,fr73,fr123,fr156,fr193,fr62,fr43,fr195,fr133,fr210,fr199,fr197,fr200],[2,2847668,392722,498910,6511118,498910,8514114,2591961,704248,26677910,10003884,4629028,3186338,21909390,845124,27225424]⟩,⟨[fr76,fr1,fr14,fr3,fr26,fr123,fr156,fr193,fr62,fr43,fr194,fr195,fr133,fr210,fr199,fr201],[2,2847668,392722,20714306,498910,498910,8514114,2591961,704248,33189028,6511118,16515002,4629028,3186338,21909390,19869182]⟩,⟨[fr76,fr1,fr14,fr2,fr25,fr26,fr156,fr193,fr62,fr43,fr194,fr195,fr133,fr210,fr197,fr198],[4,5695336,785444,41428612,997820,997820,15032588,5433377,1408496,66378056,13022236,31034364,9258056,6372676,1690248,44816600]⟩,⟨[fr76,fr1,fr14,fr3,fr26,fr73,fr123,fr222,fr156,fr91,fr62,fr27,fr43,fr133,fr223,fr155],[216,307548144,42413976,91273392,34764252,3125141776,130354392,1172734460,5763406376,1128632203,76058784,19118028,459273248,997003752,2656264948,2100209708]⟩,⟨[fr76,fr1,fr14,fr3,fr26,fr73,fr123,fr156,fr193,fr62,fr27,fr43,fr224,fr133,fr225,fr198],[2304,3280513536,452415744,973582848,1852711564,16727686900,2872339724,14403450136,4709135625,811293696,203925632,21506073356,6929283560,10634706688,1481892876,50513166724]⟩,⟨[fr76,fr1,fr14,fr16,fr3,fr73,fr123,fr222,fr156,fr91,fr62,fr27,fr133,fr226,fr223,fr155],[108,153774072,21206988,100623770,45636696,1892831282,47795070,760188490,3542223976,794629271,38029392,9559014,498501876,17382126,2388442160,1258690366]⟩,⟨[fr76,fr1,fr14,fr15,fr2,fr3,fr26,fr123,fr156,fr193,fr62,fr27,fr43,fr224,fr133,fr198],[18,25629012,3534498,142262342,228210877,7606116,2897021,10862866,89372378,28107156,6338232,1593169,298701252,77289604,83083646,267283946]⟩,⟨[fr76,fr1,fr14,fr28,fr3,fr17,fr123,fr222,fr156,fr91,fr62,fr27,fr43,fr155,fr134,fr230],[4,5695336,785444,17052076,1690248,35201376,4989100,17544572,95189076,13753333,1408496,997820,49325980,29569780,52102660,11588084]⟩,⟨[fr76,fr1,fr14,fr26,fr17,fr123,fr156,fr193,fr62,fr43,fr155,fr134,fr243,fr199,fr197,fr200],[2,2847668,392722,498910,11001704,498910,8514114,2591961,704248,33189028,10003884,6511118,3186338,21909390,845124,20714306]⟩,⟨[fr76,fr1,fr14,fr3,fr26,fr17,fr123,fr156,fr193,fr62,fr43,fr155,fr134,fr243,fr199,fr201],[2,2847668,392722,20714306,498910,11001704,498910,8514114,2591961,704248,33189028,10003884,6511118,3186338,21909390,19869182]⟩,⟨[fr76,fr1,fr14,fr2,fr3,fr26,fr17,fr123,fr156,fr193,fr62,fr27,fr43,fr198,fr155,fr154],[18,25629012,3534498,228210877,7606116,2897021,83083646,10862866,89372378,28107156,6338232,1593169,298701252,267283946,142262342,64972738]⟩,⟨[fr76,fr1,fr14,fr15,fr2,fr3,fr26,fr17,fr123,fr156,fr193,fr62,fr27,fr43,fr198,fr157],[18,25629012,3534498,142262342,228210877,7606116,2897021,83083646,10862866,89372378,28107156,6338232,1593169,298701252,267283946,77289604]⟩,⟨[fr76,fr1,fr14,fr3,fr18,fr123,fr156,fr91,fr62,fr34,fr252,fr253,fr194,fr195,fr43,fr223],[4,5695336,785444,1690248,11001704,29847382,74727352,9240859,1408496,4629028,24858282,498910,61740980,98624470,41519774,1906504]⟩]
private theorem frk13:FQ.allOk 15 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr76,fr1,fr14,fr36,fr25,fr3,fr18,fr156,fr193,fr62,fr34,fr253,fr194,fr43,fr254,fr198],[28,39867352,5498108,232943792,117784640,11831736,77011928,105228116,31048899,9859472,32403196,11778464,317114704,464646392,16572188,701037880]⟩,⟨[fr76,fr1,fr14,fr25,fr3,fr18,fr123,fr156,fr91,fr62,fr34,fr252,fr194,fr195,fr43,fr255],[4,5695336,785444,37828024,1690248,11001704,(-2492632),10047324,3775133,1408496,4629028,35335392,82695200,64377952,31042664,997820]⟩,⟨[fr76,fr1,fr14,fr3,fr18,fr73,fr123,fr156,fr91,fr62,fr34,fr260,fr253,fr224,fr43,fr261],[124,176555416,24348764,52397688,341052824,7876464,1817795380,4101600988,640522163,43663376,143499868,1294302340,52349304,929421908,2049843272,73766188]⟩,⟨[fr76,fr1,fr14,fr15,fr2,fr3,fr18,fr123,fr156,fr91,fr62,fr34,fr260,fr224,fr43,fr262],[4,5695336,785444,34027824,70670784,1690248,11001704,16421380,47875348,3775133,1408496,4629028,16421380,38424788,66378056,997820]⟩,⟨[fr76,fr1,fr14,fr2,fr3,fr5,fr73,fr123,fr156,fr91,fr62,fr253,fr224,fr138,fr139,fr133],[4,5695336,785444,169386308,1690248,6372676,119669744,52799160,120630908,8764233,1408496,498910,107645328,(-53291688),47810060,22003408]⟩,⟨[fr76,fr1,fr14,fr36,fr2,fr3,fr18,fr123,fr156,fr193,fr62,fr34,fr271,fr43,fr198,fr272],[2,2847668,392722,3965992,34836482,845124,5500852,(-3006302),1503690,4216629,704248,2314514,249455,38178128,34394982,511752]⟩,⟨[fr76,fr1,fr14,fr2,fr25,fr3,fr18,fr79,fr123,fr193,fr62,fr34,fr273,fr43,fr198,fr255],[4,5695336,785444,82695200,7995600,1690248,11001704,12983028,(-14007808),9440561,1408496,4629028,6012208,72390264,52862776,997820]⟩,⟨[fr76,fr1,fr14,fr15,fr2,fr3,fr18,fr73,fr275,fr123,fr156,fr91,fr62,fr34,fr276,fr277],[12,17086008,2356332,104526380,12964032,5070744,33005112,199134168,111773276,314211504,226427668,41259999,4225488,13887084,36075624,2993460]⟩,⟨[fr76,fr1,fr14,fr2,fr3,fr26,fr32,fr29,fr73,fr275,fr123,fr278,fr156,fr64,fr279,fr27],[972,1383966648,190862892,4818480282,410730264,156439134,493306968,1331069972,8259495980,4750968128,13508429176,1511498672,11665904724,342264528,2090546847,86031126]⟩,⟨[fr76,fr1,fr14,fr15,fr2,fr16,fr3,fr18,fr123,fr278,fr156,fr64,fr279,fr34,fr260,fr253],[4,5695336,785444,96132,25763072,29435912,1690248,11001704,16917384,23953492,48867356,1408496,8764233,4629028,11928284,498910]⟩,⟨[fr76,fr1,fr14,fr2,fr3,fr5,fr18,fr32,fr73,fr123,fr278,fr222,fr156,fr64,fr279,fr271],[4,5695336,785444,15881004,1690248,561350,5811326,10380756,13974500,(-4989100),13000250,10953242,48867356,1408496,8764233,498910]⟩,⟨[fr76,fr1,fr14,fr15,fr2,fr3,fr18,fr73,fr275,fr123,fr156,fr64,fr279,fr34,fr276,fr277],[12,17086008,2356332,104526380,12964032,5070744,33005112,199134168,111773276,314211504,226427668,4225488,41259999,13887084,36075624,2993460]⟩,⟨[fr76,fr14,fr15,fr2,fr16,fr77,fr70,fr4,fr5,fr18,fr29,fr123,fr278,fr280,fr281,fr144],[2,392722,6012208,16532184,18430188,2930009,3775133,498910,2525914,660424,3226952,(-3226952),8322933,(-1785278),(-2847668),704248]⟩,⟨[fr76,fr14,fr15,fr2,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr123,fr282,fr283,fr144,fr284],[60,11781660,180366240,296215128,166613336,186541912,237713064,263066784,14967300,95590140,110017040,(-296558952),(-424582444),28476680,21127440,74906397]⟩,⟨[fr76,fr15,fr2,fr3,fr4,fr5,fr18,fr29,fr275,fr123,fr278,fr282,fr283,fr144,fr285,fr93],[84,393294928,729481776,35495208,20954220,150504,133675692,64906728,140782192,357439848,332258112,387700572,39867352,29578416,(-79277793),16494324]⟩,⟨[fr76,fr14,fr15,fr2,fr3,fr26,fr18,fr29,fr73,fr275,fr123,fr278,fr282,fr283,fr144,fr286],[12,2356332,48288432,2348040,5070744,2993460,19118028,9258056,23847344,33069068,92942608,41507192,87316036,5695336,4225488,17312319]⟩,⟨[fr76,fr14,fr15,fr2,fr16,fr77,fr70,fr4,fr5,fr18,fr29,fr78,fr123,fr278,fr287,fr144],[2,392722,6012208,16532184,18430188,2930009,3775133,498910,2525914,660424,3226952,1062390,(-3226952),8322933,1785278,704248]⟩,⟨[fr288,fr1,fr14,fr36,fr3,fr31,fr290,fr18,fr291,fr9,fr21,fr22,fr34,fr41,fr43,fr46],[2,2049210,386372,25261974,463460,22582408,679704,5753012,679704,983570,(-4364729),702548,2567166,250130,31312190,3251712]⟩,⟨[fr293,fr14,fr36,fr2,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr78,fr79,fr80,fr74,fr81],[30,5795580,412441410,147015714,80205338,93998206,123514392,130466292,7503900,47787690,57530120,30738150,221565432,5667051,10538220,151528326]⟩,⟨[fr293,fr36,fr2,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr78,fr79,fr21,fr64,fr12,fr81],[30,412441410,147015714,80205338,93998206,123514392,130466292,7503900,47787690,57530120,30738150,221565432,37281711,10538220,5795580,151528326]⟩,⟨[fr293,fr14,fr36,fr2,fr3,fr26,fr18,fr32,fr29,fr78,fr73,fr88,fr85,fr89,fr90,fr22],[2,386372,52069116,49068304,463460,500260,3185846,3633552,500260,2049210,29145518,5432748,4072236,21994490,2863949,702548]⟩,⟨[fr293,fr14,fr36,fr2,fr3,fr26,fr18,fr32,fr29,fr78,fr73,fr88,fr85,fr89,fr91,fr64],[2,386372,52069116,49068304,463460,500260,3185846,3633552,500260,2049210,29145518,5432748,4072236,21994490,2863949,702548]⟩,⟨[fr292,fr1,fr36,fr2,fr77,fr70,fr4,fr5,fr6,fr32,fr72,fr92,fr93,fr97,fr95,fr98],[6,6147630,82488282,9199366,9790194,11180574,1500780,9557538,1354438,35872510,78573010,4810796,1159116,25254721,2107644,25254721]⟩,⟨[fr292,fr1,fr36,fr2,fr77,fr70,fr4,fr5,fr6,fr32,fr72,fr92,fr101,fr12,fr100,fr98],[6,6147630,82488282,9199366,9790194,11180574,1500780,9557538,1354438,35872510,78573010,4810796,25254721,1159116,2107644,25254721]⟩,⟨[fr292,fr1,fr36,fr2,fr77,fr70,fr4,fr5,fr6,fr32,fr72,fr92,fr105,fr103,fr104,fr98],[6,6147630,82488282,9199366,9790194,11180574,1500780,9557538,1354438,35872510,78573010,4810796,25254721,1159116,2107644,25254721]⟩,⟨[fr292,fr36,fr2,fr77,fr70,fr4,fr5,fr18,fr7,fr71,fr92,fr108,fr114,fr83,fr115,fr98],[12,129758382,54271242,19580388,22361148,3001560,2206095,16908981,35218182,12295260,9621592,35872510,2318232,27259896,4215288,14964096]⟩,⟨[fr293,fr1,fr14,fr36,fr16,fr77,fr70,fr4,fr18,fr29,fr79,fr142,fr122,fr123,fr61,fr124],[14,14344470,2704604,132328944,33846702,120604970,3561762,3501820,22300922,11980108,91873938,60143714,7053016,(-72123822),18808735,4917836]⟩,⟨[fr293,fr1,fr14,fr36,fr16,fr25,fr77,fr70,fr4,fr5,fr79,fr123,fr125,fr126,fr133,fr301],[3,3073815,579558,65746760,21869617,29854404,17251963,17947153,750390,4778769,48485871,(-29854404),6178433,1053822,17259036,24502619]⟩,⟨[fr293,fr1,fr14,fr36,fr2,fr16,fr77,fr70,fr4,fr17,fr79,fr123,fr125,fr126,fr136,fr137],[10,10246050,1931860,137480470,49005238,7558406,41171464,43488764,2501300,57530120,63609094,(-50509442),12427237,3512740,15929230,50509442]⟩,⟨[fr293,fr1,fr36,fr16,fr25,fr77,fr4,fr5,fr79,fr142,fr123,fr143,fr93,fr144,fr133,fr303],[8,8196840,74090070,10459904,7823132,69934772,2001040,12743384,57507044,35894306,(-43717438),10493437,1545488,2810192,46024096,5516474]⟩,⟨[fr293,fr1,fr36,fr2,fr77,fr4,fr5,fr29,fr79,fr142,fr123,fr143,fr93,fr144,fr133,fr304],[3,3073815,28926466,4570759,23940160,750390,4778769,648295,14709003,12317675,(-12965970),3363694,579558,1053822,15314151,3644771]⟩,⟨[fr293,fr1,fr36,fr2,fr16,fr77,fr70,fr4,fr17,fr79,fr123,fr143,fr93,fr144,fr136,fr137],[10,10246050,137480470,49005238,7558406,41171464,43488764,2501300,57530120,63609094,(-50509442),12427237,1931860,3512740,15929230,50509442]⟩]
private theorem frk14:FQ.allOk 15 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr293,fr1,fr36,fr2,fr16,fr25,fr77,fr4,fr5,fr79,fr142,fr123,fr152,fr12,fr153,fr133],[10,10246050,93991706,5516474,7558406,7020678,84660228,2501300,15929230,63609094,43488764,(-50509442),12427237,1931860,3512740,57530120]⟩,⟨[fr293,fr1,fr36,fr2,fr16,fr77,fr70,fr4,fr17,fr79,fr123,fr152,fr12,fr153,fr136,fr137],[10,10246050,137480470,49005238,7558406,41171464,43488764,2501300,57530120,63609094,(-50509442),12427237,1931860,3512740,15929230,50509442]⟩,⟨[fr293,fr1,fr14,fr36,fr3,fr123,fr222,fr156,fr193,fr62,fr27,fr43,fr312,fr133,fr313,fr199],[200,204921000,38637200,402765900,46346000,929609660,708616920,5441882800,24877445,70254800,185921932,3327933000,3028010176,5347403432,135895932,8281758660]⟩,⟨[fr293,fr1,fr14,fr36,fr275,fr123,fr156,fr91,fr62,fr27,fr43,fr312,fr133,fr314,fr197,fr58],[2,2049210,386372,3989480,14501890,46006970,41488338,6866029,702548,500260,33279330,5818834,18141092,6503424,463460,7611364]⟩,⟨[fr293,fr1,fr14,fr36,fr123,fr156,fr193,fr62,fr27,fr43,fr312,fr133,fr314,fr199,fr197,fr200],[4,4098420,772744,36982740,5002600,24969116,8020777,1405096,1000520,66558660,11637668,36282184,13006848,87011340,926920,71788612]⟩,⟨[fr293,fr1,fr14,fr36,fr3,fr123,fr156,fr193,fr62,fr27,fr43,fr312,fr133,fr314,fr199,fr201],[4,4098420,772744,36982740,71788612,5002600,24969116,8020777,1405096,1000520,66558660,11637668,36282184,13006848,87011340,70861692]⟩,⟨[fr293,fr1,fr14,fr28,fr3,fr17,fr73,fr123,fr222,fr156,fr91,fr62,fr27,fr43,fr224,fr230],[2,2049210,386372,462792,463460,18141092,7612032,2501300,8701134,47289094,6866029,702548,500260,25204506,15204558,5818834]⟩,⟨[fr293,fr1,fr14,fr26,fr17,fr123,fr222,fr156,fr91,fr62,fr27,fr43,fr224,fr243,fr197,fr58],[14,14344470,2704604,2378760,69311568,7994060,39974850,228261226,29032123,4917836,1123060,232955310,104528898,2085842,3244220,22355668]⟩,⟨[fr293,fr1,fr14,fr36,fr26,fr17,fr123,fr156,fr193,fr62,fr43,fr224,fr243,fr199,fr197,fr200],[4,4098420,772744,32980660,1000520,23012048,1000520,16964956,5019217,1405096,66558660,21011008,6371692,42988460,926920,40772492]⟩,⟨[fr293,fr1,fr14,fr36,fr3,fr26,fr17,fr123,fr156,fr193,fr62,fr43,fr224,fr243,fr199,fr201],[4,4098420,772744,32980660,40772492,1000520,23012048,1000520,16964956,5019217,1405096,66558660,21011008,6371692,42988460,39845572]⟩,⟨[fr293,fr1,fr14,fr36,fr26,fr123,fr156,fr193,fr62,fr43,fr210,fr314,fr133,fr199,fr197,fr200],[4,4098420,772744,32980660,1000520,1000520,16964956,5019217,1405096,66558660,6371692,21011008,10268664,42988460,926920,40772492]⟩,⟨[fr293,fr1,fr14,fr36,fr3,fr26,fr123,fr156,fr193,fr62,fr43,fr210,fr314,fr133,fr199,fr201],[4,4098420,772744,32980660,40772492,1000520,1000520,16964956,5019217,1405096,66558660,6371692,21011008,10268664,42988460,39845572]⟩,⟨[fr293,fr1,fr14,fr36,fr2,fr25,fr26,fr79,fr123,fr193,fr62,fr43,fr210,fr133,fr197,fr198],[4,4098420,772744,53991668,40772492,10505504,1000520,4046052,(-9504984),7645593,1405096,66558660,6371692,10268664,926920,53493964]⟩,⟨[fr293,fr1,fr14,fr36,fr28,fr3,fr26,fr17,fr123,fr222,fr156,fr91,fr62,fr43,fr210,fr224],[2,2049210,386372,3593792,1571444,463460,500260,5134332,500260,4298846,25677862,2863949,702548,31707886,3185846,14804350]⟩,⟨[fr293,fr1,fr14,fr36,fr3,fr18,fr123,fr156,fr91,fr62,fr34,fr260,fr252,fr253,fr43,fr272],[6,6147630,1159116,23818009,1390380,17259036,24495746,71437366,13094187,2107644,7701498,16105885,37388079,750390,62449911,36502118]⟩,⟨[fr293,fr1,fr14,fr36,fr3,fr18,fr123,fr156,fr91,fr62,fr34,fr252,fr253,fr43,fr198,fr254],[82,84017610,15841252,901975942,19001860,235873492,404896426,1116553130,41883642,28804468,105253806,112681956,29221447,1251770574,1306925668,37932234]⟩,⟨[fr293,fr1,fr14,fr36,fr2,fr25,fr3,fr18,fr79,fr123,fr193,fr62,fr34,fr43,fr198,fr255],[4,4098420,772744,54992188,70861692,11506024,926920,11506024,8048132,(-11506024),7145333,1405096,5134332,66558660,43488764,1000520]⟩,⟨[fr293,fr1,fr14,fr36,fr2,fr3,fr5,fr123,fr278,fr156,fr91,fr62,fr253,fr138,fr139,fr133],[6,6147630,1159116,82488282,21282194,1390380,9557538,24495746,53493964,71437366,13094187,2107644,750390,(-114137866),16991846,34518072]⟩,⟨[fr293,fr1,fr14,fr36,fr2,fr3,fr18,fr123,fr156,fr193,fr62,fr34,fr271,fr43,fr198,fr272],[4,4098420,772744,75002588,69861172,926920,11506024,(-6503424),1957068,8395983,1405096,5134332,500260,76563860,68501764,1500824]⟩,⟨[fr293,fr1,fr14,fr36,fr3,fr18,fr73,fr275,fr123,fr156,fr91,fr62,fr34,fr276,fr323,fr277],[2,2049210,386372,13167830,463460,5753012,32715264,18837506,52510394,37152722,6866029,702548,2567166,6503424,564066,500260]⟩,⟨[fr293,fr1,fr14,fr28,fr3,fr18,fr73,fr275,fr123,fr156,fr91,fr62,fr34,fr276,fr323,fr277],[2,2049210,386372,13167830,463460,5753012,19547434,18837506,52510394,37152722,6866029,702548,2567166,6503424,564066,500260]⟩,⟨[fr293,fr1,fr14,fr36,fr3,fr26,fr32,fr29,fr73,fr275,fr123,fr278,fr156,fr64,fr279,fr27],[162,165986010,31296132,1897784691,37540260,26184753,338065017,150186619,463845574,695378209,2033814296,435882130,1892154354,56906388,346670325,14336307]⟩,⟨[fr293,fr1,fr14,fr36,fr16,fr25,fr3,fr18,fr123,fr278,fr156,fr64,fr279,fr34,fr252,fr253],[6,6147630,1159116,39923894,50291284,4290348,1390380,17259036,24495746,32211770,71437366,2107644,13094187,7701498,21282194,750390]⟩,⟨[fr293,fr1,fr14,fr36,fr2,fr3,fr5,fr18,fr32,fr123,fr278,fr222,fr156,fr64,fr279,fr271],[6,6147630,1159116,80504236,4290348,1390380,8716807,840731,32836610,(-7503900),20502295,15999823,71437366,2107644,13094187,750390]⟩,⟨[fr293,fr1,fr14,fr28,fr3,fr18,fr73,fr275,fr123,fr156,fr64,fr279,fr34,fr276,fr323,fr277],[2,2049210,386372,13167830,463460,5753012,19547434,18837506,52510394,37152722,702548,6866029,2567166,6503424,564066,500260]⟩,⟨[fr293,fr1,fr14,fr36,fr3,fr18,fr73,fr275,fr123,fr156,fr64,fr279,fr34,fr276,fr323,fr277],[2,2049210,386372,13167830,463460,5753012,32715264,18837506,52510394,37152722,702548,6866029,2567166,6503424,564066,500260]⟩,⟨[fr293,fr14,fr36,fr2,fr16,fr77,fr70,fr4,fr18,fr29,fr142,fr123,fr280,fr281,fr144,fr324],[10,1931860,95528248,7053016,16115626,83123686,1536542,2501300,15929230,8557220,41952222,(-50509442),(-73855144),(-10246050),3512740,12427237]⟩,⟨[fr293,fr14,fr36,fr2,fr16,fr77,fr70,fr4,fr18,fr29,fr142,fr123,fr280,fr281,fr144,fr325],[10,1931860,95528248,7053016,16115626,83123686,1536542,2501300,15929230,8557220,41952222,(-50509442),(-73855144),(-10246050),3512740,12427237]⟩,⟨[fr293,fr14,fr36,fr25,fr3,fr4,fr26,fr18,fr29,fr275,fr123,fr280,fr281,fr144,fr43,fr326],[246,47523756,2312575868,456053472,57005580,20472588,41059392,391859058,210507612,1028384302,2459651214,1473993224,(-252052830),86413404,3882849978,311320551]⟩,⟨[fr293,fr14,fr36,fr2,fr77,fr70,fr4,fr5,fr123,fr278,fr280,fr281,fr144,fr138,fr139,fr133],[3,579558,41244141,24643361,4895097,5590287,750390,4778769,(-5211043),12427237,(-2272964),(-3073815),1053822,(-22151101),(-5211043),17259036]⟩,⟨[fr293,fr14,fr36,fr2,fr16,fr77,fr70,fr4,fr18,fr29,fr142,fr123,fr282,fr283,fr144,fr284],[10,1931860,95528248,7053016,16115626,83123686,1536542,2501300,15929230,8557220,41952222,(-50509442),(-70439794),3415350,3512740,12427237]⟩,⟨[fr293,fr2,fr3,fr4,fr5,fr123,fr282,fr283,fr144,fr285,fr93,fr133,fr329,fr43,fr273,fr334],[2,35433446,463460,500260,3185846,(-1300),6113218,683070,702548,(-1863429),386372,11506024,27498694,33280630,1300,15993970]⟩]
private theorem frk15:FQ.allOk 15 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr293,fr2,fr3,fr5,fr26,fr73,fr123,fr282,fr283,fr144,fr285,fr93,fr133,fr138,fr139,fr356],[2,46420916,463460,3185846,500260,26498130,21994490,50104798,683070,702548,(-2863949),386372,11506024,6781200,21494230,53493964]⟩,⟨[fr293,fr14,fr36,fr16,fr3,fr26,fr18,fr29,fr73,fr275,fr123,fr278,fr282,fr283,fr144,fr286],[6,1159116,74713108,136398,1390380,1500780,9557538,5134332,9848664,16123058,44735622,21247848,43326466,2049210,2107644,8591847]⟩,⟨[fr293,fr14,fr36,fr2,fr77,fr4,fr6,fr18,fr29,fr78,fr275,fr142,fr123,fr278,fr287,fr144],[21,4056906,227805121,111599661,73397688,5252730,3440961,33451383,19117149,5605957,21771857,39132009,7066413,43446945,15910748,7376754]⟩]
private theorem frk16:FQ.allOk 15 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr76,fr1,fr15,fr2,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr79,fr92,fr93,fr94,fr95,fr96],[30,42715020,90183120,148107564,83306668,93270956,43950135,56626995,7483650,47795070,55008520,183814542,74906397,5890830,37069869,10563720,37069869]⟩,⟨[fr76,fr1,fr15,fr2,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr79,fr92,fr99,fr12,fr100,fr96],[30,42715020,90183120,148107564,83306668,93270956,43950135,56626995,7483650,47795070,55008520,183814542,74906397,37069869,5890830,10563720,37069869]⟩,⟨[fr76,fr1,fr15,fr2,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr79,fr92,fr102,fr103,fr104,fr96],[30,42715020,90183120,148107564,83306668,93270956,43950135,56626995,7483650,47795070,55008520,183814542,74906397,37069869,5890830,10563720,37069869]⟩,⟨[fr76,fr15,fr2,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr78,fr92,fr93,fr111,fr112,fr113,fr96],[30,90183120,148107564,83306668,93270956,43950135,56626995,7483650,47795070,55008520,42715020,74906397,512121,5378709,226529562,10563720,37069869]⟩,⟨[fr76,fr1,fr14,fr15,fr2,fr3,fr18,fr258,fr123,fr156,fr91,fr62,fr34,fr253,fr224,fr43,fr259],[4,5695336,785444,119669744,49716564,1690248,11001704,47810060,52799160,120630908,8764233,1408496,4629028,498910,107645328,66378056,47810060]⟩,⟨[fr293,fr1,fr36,fr2,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr79,fr92,fr93,fr94,fr95,fr96],[60,61476300,824882820,294031428,160410676,187996412,97901940,111805740,15007800,95575380,115060240,381654564,149126844,11591160,75764163,21076440,75764163]⟩,⟨[fr293,fr1,fr36,fr2,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr79,fr92,fr99,fr12,fr100,fr96],[60,61476300,824882820,294031428,160410676,187996412,97901940,111805740,15007800,95575380,115060240,381654564,149126844,75764163,11591160,21076440,75764163]⟩,⟨[fr293,fr1,fr36,fr2,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr79,fr92,fr102,fr103,fr104,fr96],[60,61476300,824882820,294031428,160410676,187996412,97901940,111805740,15007800,95575380,115060240,381654564,149126844,75764163,11591160,21076440,75764163]⟩,⟨[fr293,fr36,fr2,fr16,fr25,fr77,fr70,fr4,fr5,fr29,fr7,fr78,fr92,fr111,fr112,fr113,fr96],[9,122788740,43727241,22992094,27947813,14685291,16770861,2251170,14336307,16944475,943683,9221445,22180290,1738674,65337210,3161466,11223072]⟩,⟨[fr293,fr2,fr77,fr70,fr4,fr258,fr123,fr282,fr283,fr144,fr285,fr93,fr133,fr329,fr43,fr259,fr136],[1,13149352,1367537,1599267,250130,3197884,3197884,9453677,341535,351274,(-132081),193186,5753012,13748047,10242597,3197884,1592923]⟩,⟨[fr293,fr36,fr2,fr3,fr4,fr5,fr258,fr123,fr282,fr283,fr144,fr285,fr93,fr133,fr43,fr259,fr333],[2,27496094,35430846,463460,500260,3185846,15991370,15991370,38098558,683070,702548,(-1863429),386372,11506024,33279330,15991370,43488764]⟩,⟨[fr293,fr36,fr2,fr3,fr4,fr5,fr351,fr123,fr282,fr283,fr144,fr285,fr93,fr133,fr43,fr352,fr353],[4,54992188,70861692,926920,1000520,6371692,11506024,(-11506024),(-10780412),1366140,1405096,7145333,772744,23012048,66558660,11506024,43488764]⟩]
private theorem frk17:FQ.allOk 16 frc17=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG64_skip_0_63:MixRules62 .skip 64 ⟨18090258,17667696,-16594514,3775133,9936409,-13710942,-4435557,0,1423834,16717046,249455,1593169,-3758147,0,0,196361,352124⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 0 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 0 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.pos um ut ez erz az z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 1 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.floor ez ezr erz z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha h.bi av ezr erz z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 3 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ue ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 6 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (219) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 7 ζ h.q.hc h.q.hX h.bi h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.limit ut erz z0x0 z0x1 d1x0 d1x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 9 ζ h.q.hc h.q.hX h.bi h.limit h.pay.pole.1 re un ue z0x0 z0x1 d0x0 d1x3 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.he.1 h.q.hv.2 z0x0 d0x0 d1x3 d2x0 d3x0 d3x1 vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 10 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 12 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 13 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 15 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi re ut ue erz z0x0 z0x1 d0x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 16 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 17 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.pay.floor av ezr erz z0x0 z0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 19 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.floor um rb ez ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 20 ζ h.q.hX h.q.hi h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 un uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 0 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 21 ζ h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 1 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 22 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv cm ie gr z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 23 ζ h.q.hX h.q.hi h.b0 h.pay.pos ut uv cm hg ie ef gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 2 ζ h.q.hX h.q.hi h.q.hv.2 h.bi h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 3 ζ h.q.hX h.q.hi h.q.hv.2 h.bi h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 4 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv hg ie hs hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 5 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv hg ie hs wax0 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 6 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv hg ie hs wax0 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 24 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.pay.pos h.pay.pole.1 uk ur hs rv g0x0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 3 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hs hX xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 7 ζ h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut uk cm hs rv xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 8 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax2
   ·rcases step53 r (57) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 9 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (35) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 0 h.q.hv.1 h.b0 h.so ie wax0 d0x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 25 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 26 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 11 ζ h.q.hc h.q.hX h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d1x0 d1x1 d1x5
   ·rcases splitGap53 h.q.hp (by decide) (25) with d0x0|d0x0
    ·rcases step53 k (37) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 12 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax2 wax3 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 k (38) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 27 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 wax3 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 28 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 wax3 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 13 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax2 wax3 d1x1 d1x2
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 14 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut av ie high.eq g0x0 wax0 wax1 wax2 d0x0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d3x0
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 T (49) with d5x0|d5x0
          ·rcases step53 p (149) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk8 0 h.q.hv.1 h.q.hv.2 un ie lm high.eq g0x0 wax0 d0x1 d2x0 d5x0 d6x0
           ·rcases step53 k (68) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases step53 p (204) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 0 un lm high.eq g0x0 wax0 d0x1 d2x0 d3x0 d5x0 d9x0 d10x0
               ·rcases step53 k (69) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 lm high.eq g0x0 wax0 d2x0 d3x0 d9x0 d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 16 ζ h.q.hc h.q.hX h.q.hi h.q.ha g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0 d8x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 17 ζ h.q.hc h.q.hX ie high.eq g0x0 eq7 y7 d0x1 d1x0 d3x0 d4x0 d5x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 18 ζ h.q.hc h.q.hX h.bi high.eq g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0 d7x0 d8x0
          ·rcases splitGap53 h.modT (by decide) (12) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 d4x0 d5x0 d6x0
           ·rcases step53 k (68) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d7x0
            ·rcases step53 p (155) with d8x0|d8x0
             ·rcases step53 b (0) with d9x0|d9x0
              ·rcases step53 i (0) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 6 h.pay.floor high.eq high.w5 g0x0 eq7 d2x0 d7x0 d8x0 d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 19 ζ h.q.hc h.q.hX h.pay.floor ie high.eq g0x0 eq7 y7 d1x0 d3x0 d4x0 d6x0 d7x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 20 ζ h.q.hc h.q.hX h.bi h.pay.floor high.eq g0x0 eq7 y7 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0 d9x0
             ·rcases step53 b (0) with d9x0|d9x0
              ·rcases step53 i (0) with d10x0|d10x0
               ·rcases step53 k (69) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 lm high.eq g0x0 wax0 d2x0 d3x0 d10x0 d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 21 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.pay.floor g0x0 eq7 y7 d1x0 d2x0 d3x0 d4x0 d6x0 d9x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 29 ζ h.q.hc h.q.hX ie g0x0 eq7 y7 d1x0 d3x0 d4x0 d6x0 d7x0 d8x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 30 ζ h.q.hc h.q.hX h.bi g0x0 eq7 y7 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0 d8x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d4x2
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 p (176) with d4x0|d4x0
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d5x0 d6x0
           ·rcases step53 r (44) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 2 h.q.hv.1 ya hg ie lm d2x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 22 ζ h.q.hc h.q.hX h.bi h.pay.floor ie high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d3x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 23 ζ h.q.hc h.q.hX h.bi h.pay.floor ie high.eq g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d5x0 d6x0
           ·rcases step53 r (44) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 2 h.q.hv.1 ya hg ie lm d2x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 24 ζ h.q.hc h.q.hX h.q.hv.1 h.bi ie high.eq high.w5 g0x0 wax0 y7 d0x1 d3x0 d4x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 25 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor high.eq g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d5x0
        ·rcases step53 k (69) with d4x0|d4x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d4x0 d5x0
          ·rcases step53 r (44) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 2 h.q.hv.1 ya hg ie lm d2x0 d5x0 d6x0
           ·rcases step53 e (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.hv.1 ie high.w5 g0x0 wax0 d4x0 d6x0 d7x0
            ·rcases step53 T (49) with d8x0|d8x0
             ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 26 ζ h.q.hc h.q.hX h.q.hv.2 h.bi um high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d6x0 d7x0 d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 d3x0 d8x0 d9x0
             ·rcases step53 p (138) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.hv.1 h.q.hv.2 h.pay.floor ie high.eq high.w5 g0x0 wax0 d6x0 d9x0
              ·rcases step53 k (68) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 4 h.q.hv.1 h.q.hv.2 ie high.w5 g0x0 wax0 d6x0 d10x0
               ·rcases step53 b (0) with d11x0|d11x0
                ·rcases step53 i (0) with d12x0|d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 high.w5 g0x0 wax0 d4x0 d6x0 d7x0 d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 27 ζ h.q.hc h.q.hX h.pay.floor um high.eq g0x0 eq7 y7 d1x0 d6x0 d7x0 d8x0 d10x0 d11x0 d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 28 ζ h.q.hc h.q.hX h.bi h.pay.floor um high.eq g0x0 eq7 y7 d1x0 d6x0 d7x0 d8x0 d10x0 d11x0
         ·rcases step53 r (44) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 hg high.eq eq7 d3x2 d4x0 d5x0
          ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 29 ζ h.q.hc h.q.hX h.q.hi h.bi h.pay.floor um high.eq g0x0 eq7 y7 d0x1 d1x0 d4x0 d5x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 30 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor um high.eq g0x0 eq7 y7 d0x1 d1x0 d4x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x4
     ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
      ·rcases step53 r (42) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 5 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases step53 p (514) with d4x0|d4x0
         ·rcases step53 k (69) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 31 ζ h.q.hc h.q.hX h.bi ut high.eq g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi ut g0x0 eq7 y7 d0x0 d0x3 d1x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 1 ζ h.q.hc h.q.hX h.q.ha h.bi ut high.eq g0x0 wax0 y7 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 6 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut ay high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x0 d3x0
        ·rcases step53 p (504) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 2 ζ h.q.hc h.q.hX h.bi ut ie high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d2x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut high.eq g0x0 wax0 y7 d0x0 d0x1 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 4 ζ h.q.hc h.q.hX h.q.hi h.bi h.pay.pole.1 ie high.eq g0x0 wax0 y7 d0x3 d1x0 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 7 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·rcases step53 p (514) with d3x0|d3x0
        ·rcases step53 a (0) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 2 h.q.he.2 high.eq g0x0 eq7 d0x2 d0x3 d1x0 d2x0 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi ut high.eq g0x0 eq7 y7 d0x0 d0x3 d1x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 6 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi ut hg high.eq eq7 y7 d0x0 d0x2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 8 ζ h.q.hc h.q.hX h.q.hi h.bi h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 10 ζ h.q.hc h.q.hX h.q.hi h.bi h.pay.pole.1 ut uv ie high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 12 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 13 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 14 ζ h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 ut av lm high.eq high.w2 g0x0 g0x1 y d0x0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 15 ζ h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 16 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut av cm high.eq high.w2 g0x1 y
theorem mixG64_skip_1_63:MixRules62 .skip 64 ⟨17947153,17715423,-16639665,3726858,10021839,-13748097,-4268827,0,1024605,50,250130,1592923,-3740979,0,0,193186,351274⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 2 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 31 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.pos um ut ez az hz.hw z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 0 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hr h.bi h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 1 ζ h.q.hc h.q.hX h.q.hv.1 h.bi un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 2 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ue ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 5 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi ut ue ezr erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (219) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 6 ζ h.q.hc h.q.hX h.bi h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 17 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.limit h.oddLimit ut ay erz z0x0 z0x1 d1x0 d1x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 7 ζ h.q.hc h.q.hX h.bi h.limit h.pay.pole.1 re un ue z0x0 z0x1 d0x0 d1x3 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.he.1 h.q.hv.2 z0x0 d0x0 d1x3 d2x0 d3x0 d3x1 vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 8 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 9 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 ut ue ez ezr erz z0x0 z0x1 d1x3
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 10 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 13 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi re ut ue erz z0x0 z0x1 d0x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 14 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 un ue ez ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 15 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 ut ue ez ezr erz z0x0 z0x1 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 16 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.pay.floor ezr erz z0x0 z0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 17 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 18 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un uv uk cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 18 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 19 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 19 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 20 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uv cm ie gr z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 21 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv cm gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 20 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 21 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 22 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 23 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 24 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 k (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 22 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ue hk g0x0 wax1 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 23 ζ h.q.hc h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 re hk g0x0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 24 ζ h.q.hc h.q.he.2 h.bi h.pay.pos uk hk g0x0 wax1 wax2 d0x0 d1x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 ue hk g0x0 wax1 wax2 d0x0 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hs g0x0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 8 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av ue cm hs xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 25 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ue cm hs rv xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos ut av hg la hw high.eq wax0 wax2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (28) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv g0x0 wax0 wax1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 d0x1 d0x2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (51) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 29 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 30 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax2 wax3 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 31 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax2 wax3 d0x1 d0x2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 wax2 d0x1 d0x2
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.modT (by decide) (12) with d2x0|d2x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d4x0
         ·rcases step53 p (167) with d5x0|d5x0
          ·rcases step53 a (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk8 1 h.q.hv.1 ie lm high.eq g0x0 wax0 d0x1 d2x0 d3x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d6x0 d7x0
            ·rcases step53 k (68) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 2 ζ h.q.hc h.q.hX h.q.he.2 h.bi high.eq high.w5 g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d5x0 d8x0
          ·rcases step53 k (68) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d6x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 3 ζ h.q.hc h.q.hX h.q.he.2 lm high.eq g0x0 wax0 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d7x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 4 ζ h.q.hc h.q.hX h.q.he.2 high.eq g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 5 ζ h.q.hc h.q.hX h.q.he.2 h.bi high.eq g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 5 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x2 d4x0
         ·rcases step53 T (49) with d5x0|d5x0
          ·rcases splitGap53 h.modT (by decide) (11) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 6 ζ h.q.hc h.q.hX h.q.hv.2 h.bi um ie high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d4x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 d3x0 d5x0 d6x0
          ·rcases step53 p (138) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 3 h.q.hv.1 h.q.hv.2 h.pay.floor ie high.eq high.w5 g0x0 wax0 d4x0 d6x0
           ·rcases step53 k (68) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 7 h.q.hv.1 h.q.hv.2 ie high.w5 g0x0 wax0 d4x0 d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 7 ζ h.q.hc h.q.hX h.pay.floor um high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d4x0 d5x0 d8x0 d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 8 ζ h.q.hc h.q.hX h.q.he.2 h.pay.floor um high.eq g0x0 eq7 y7 d1x0 d4x0 d5x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 9 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.pay.floor um high.eq g0x0 eq7 y7 d1x0 d4x0 d5x0 d7x0 d8x0
       ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d3x0
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 k (68) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d5x0
          ·rcases step53 p (155) with d6x0|d6x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 8 h.q.he.1 h.pay.floor high.eq high.w5 g0x0 wax0 d5x0 d6x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 10 ζ h.q.hc h.q.hX h.q.he.2 h.pay.floor high.eq g0x0 eq7 y7 d1x0 d2x0 d3x0 d4x0 d5x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 11 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.pay.floor high.eq g0x0 eq7 y7 d1x0 d2x0 d3x0 d4x0 d5x0 d7x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·rcases step53 k (69) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 8 h.q.he.1 lm high.eq g0x0 wax0 d8x0 d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.pay.floor hg high.eq eq7 y7 d1x0 d2x0 d4x0 d7x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 28 ζ h.q.hc h.q.hX h.q.he.2 g0x0 eq7 y7 d1x0 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 29 ζ h.q.hc h.q.hX h.q.he.2 h.bi g0x0 eq7 y7 d1x0 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 5 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d4x2 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.pay.floor um high.eq high.w5 g0x0 wax0 y7 d1x0 d2x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x4
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 k (69) with d3x0|d3x0
        ·rcases step53 a (0) with d4x0|d4x0
         ·rcases step53 r (42) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 1 h.q.ha hg high.eq d0x1 d1x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 2 high.eq g0x0 wax0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 14 ζ h.q.hc h.q.hX h.q.he.2 h.bi ut high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3 d2x0 d4x0
        ·rcases step53 p (514) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 15 ζ h.q.hc h.q.hX h.q.he.2 h.bi ut high.eq g0x0 wax0 y7 d0x0 d0x2 d0x3 d2x0 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 16 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi ut hg high.eq eq7 y7 d0x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 17 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 high.eq high.w2 g0x0 wax0 y7 d0x3 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 7 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·rcases step53 p (514) with d3x0|d3x0
        ·rcases step53 a (0) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 2 h.q.he.2 high.eq g0x0 eq7 d0x2 d0x3 d1x0 d2x0 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi ut high.eq g0x0 eq7 y7 d0x0 d0x3 d1x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 16 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi ut hg high.eq eq7 y7 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 19 ζ h.q.hc h.q.hX h.q.he.2 h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 20 ζ h.q.hc h.q.hX h.q.hv.2 h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 21 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut uv high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 24 ζ h.q.hc h.q.hX h.q.hv.2 h.bi ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 25 ζ h.q.hc h.q.hX h.q.he.2 h.bi ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 26 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos ut av la high.eq g0x0 g0x1 y d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 27 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos ut av la high.eq g0x0 g0x1 y d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 28 ζ h.q.hX h.q.he.2 h.q.ha h.bi h.pay.pos h.pay.floor ut av lm high.eq g0x0 g0x1 y d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 29 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 30 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 9 ζ h.q.hi h.b0 h.so h.pay.pos ay high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
        ·rcases step53 r (128) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 30 ζ h.q.hi h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 high.w2 g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 10 ζ h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 ay high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d3x0 d4x0 d6x0
        ·rcases step53 w (256) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 31 ζ h.q.hi h.bi h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d5x2 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 1 h.q.hv.1 h.b0 h.so ay high.eq g0x0 d0x0 d2x0 d4x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 9 h.q.hv.1 ay ie lm high.eq d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 9 h.q.hv.1 ay ie lm high.eq d4x0 d5x1
       ·rcases step53 k (128) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 4 h.q.hv.1 h.b0 h.so ya high.eq g0x0 d0x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 31 ζ h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 11 ζ h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 ya high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d3x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 9 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk16 0 ζ h.q.hi h.bi h.pay.pole.1 h.pay.floor ie high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d3x0 d3x1 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (64) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 7 h.q.he.2 h.q.hv.1 h.q.hv.2 lm g0x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 0 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos uv g0x0 g0x1 y d0x0 d0x2 d1x0 d1x1 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk16 1 ζ h.q.hX h.q.he.2 h.q.hv.1 h.bi h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk16 2 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos un ut av cm lm la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
