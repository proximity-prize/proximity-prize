import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18650133 (.sub (.v 0) (.v 1))) (.mul 17480972 (.v 1))) (.mul (-16417866) (.v 2))) (.mul 4930079 (.v 3))) (.mul 8636101 (.sub (.v 4) (.v 5)))) (.mul 8635801 (.v 6))) (.mul 5406240 (.v 7))) (.mul 246812 (.v 8))) (.mul 3655024 (.v 9))) (.mul 2601200 (.v 10))) (.mul 398850 (.v 11))) (.mul 25955 (.v 12))) (.mul 433533 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr6:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr10:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr11:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 14)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr16:FQ.R:=.le (.k 64) (.v 10)
private noncomputable def fr17:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def fr18:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def fr19:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr21:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr22:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr23:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr24:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr25:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 14)) (.v 0))
private noncomputable def fr26:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr27:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k 64)
private noncomputable def fr28:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fr29:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr30:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def fr31:FQ.R:=.le (.v 14) (.add (.v 4) (.v 0))
private noncomputable def fr32:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def fr33:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr34:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 15)) (.v 0))
private noncomputable def fr35:FQ.R:=.le (.v 15) (.add (.v 4) (.v 0))
private noncomputable def fr36:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.k 64)
private noncomputable def fr37:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr38:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def fr39:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr40:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr41:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 15)))
private noncomputable def fr42:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fr43:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr44:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 15))))) (.mul 2 (.v 8))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr46:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr47:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 15))) (.mul 2 (.v 14))
private noncomputable def fr48:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def fr49:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 15))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def fr50:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr51:FQ.R:=.le (.v 3) (.k 17)
private noncomputable def fr52:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr53:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 14))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def fr54:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def fr55:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr56:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr57:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr58:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr59:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 15))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 8))
private noncomputable def fr60:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def fr61:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14)))
private noncomputable def fr62:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr63:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.neg (.k 64))
private noncomputable def fr64:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def fr65:FQ.R:=.le (.v 14) (.neg (.k 1))
private noncomputable def fr66:FQ.R:=.le (.v 2) (.add (.v 3) (.v 14))
private noncomputable def fr67:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr68:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 14)) (.v 0))
private noncomputable def fr69:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.mul (-2) (.k 64))
private noncomputable def fr70:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))))) (.v 13)
private noncomputable def fr71:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18650133 (.sub (.v 0) (.v 1))) (.mul 17480972 (.v 1))) (.mul (-16417866) (.v 2))) (.mul 4930079 (.v 3))) (.mul 8636101 (.sub (.v 4) (.v 5)))) (.mul 8635801 (.v 6))) (.mul 5406240 (.v 7))) (.mul 50 (.v 6))) (.mul 246812 (.v 8))) (.mul 3655024 (.v 9))) (.mul (-8176213) (.v 10))) (.mul 2601200 (.v 11))) (.mul 398850 (.v 12))) (.mul 25955 (.v 13))) (.mul 433533 (.v 14))) (.k 0)
private noncomputable def fr72:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fr73:FQ.R:=.le (.sub (.v 10) (.k 64)) (.v 7)
private noncomputable def fr74:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr75:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 14)
private noncomputable def fr76:FQ.R:=.le (.sub (.mul 2 (.v 10)) (.v 0)) (.v 4)
private noncomputable def fr77:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr78:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 16))
private noncomputable def fr79:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr80:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 0)
private noncomputable def fr81:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def fr82:FQ.R:=.le (.add (.mul 2 (.v 10)) (.v 15)) (.add (.v 16) (.v 4))
private noncomputable def fr83:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 15))
private noncomputable def fr84:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fr85:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fr86:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 64)
private noncomputable def fr87:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fr88:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 2 (.k 64))
private noncomputable def fr89:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def fr90:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr91:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr92:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr93:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fr94:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 16))
private noncomputable def fr95:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def fr96:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fr97:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fr98:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 10))) (.v 16)) (.v 4))) (.v 17)
private noncomputable def fr99:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 15))
private noncomputable def fr100:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr101:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr102:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def fr103:FQ.R:=.le (.mul 2 (.k 64)) (.v 12)
private noncomputable def fr104:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def fr105:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr106:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def fr107:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fr108:FQ.R:=.le (.mul 7 (.k 64)) (.v 14)
private noncomputable def fr109:FQ.R:=.le (.v 16) (.mul 3 (.k 64))
private noncomputable def fr110:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr111:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr112:FQ.R:=.eq (.v 10) (.k 64)
private noncomputable def fr113:FQ.R:=.le (.mul 4 (.k 64)) (.v 12)
private noncomputable def fr114:FQ.R:=.le (.mul 3 (.k 64)) (.v 13)
private noncomputable def fr115:FQ.R:=.le (.mul 15 (.k 64)) (.v 14)
private noncomputable def fr116:FQ.R:=.le (.mul 3 (.v 16)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr117:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 12)
private noncomputable def fr118:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 13)
private noncomputable def fr119:FQ.R:=.le (.mul 2 (.k 64)) (.v 10)
private noncomputable def fr120:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def fr121:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 12)
private noncomputable def fr122:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 13)
private noncomputable def fr123:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr124:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 10)) (.k 64))
private noncomputable def fr125:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def fr126:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr127:FQ.R:=.le (.mul 4 (.v 10)) (.v 12)
private noncomputable def fr128:FQ.R:=.le (.mul 4 (.v 10)) (.v 16)
private noncomputable def fr129:FQ.R:=.eq (.v 7) (.v 10)
private noncomputable def fr130:FQ.R:=.eq (.v 10) (.mul 3 (.k 64))
private noncomputable def fr131:FQ.R:=.le (.mul 2 (.v 10)) (.mul 3 (.v 7))
private noncomputable def fr132:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr133:FQ.R:=.le (.mul 4 (.k 64)) (.v 7)
private noncomputable def fr134:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr135:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr136:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr137:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 4))
private noncomputable def fr138:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 64))
private noncomputable def fr139:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 64))
private noncomputable def fr140:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 16)
private noncomputable def fr141:FQ.R:=.eq (.v 16) (.sub (.add (.mul 2 (.v 10)) (.v 15)) (.v 4))
private noncomputable def fr142:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 2 (.k 64))
private noncomputable def fr143:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 3 (.k 64))
private noncomputable def fr144:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 4 (.k 64))
private noncomputable def fr145:FQ.R:=.le (.mul 3 (.k 64)) (.v 14)
private noncomputable def fr146:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr147:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr148:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 16)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr149:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 5 (.k 64))
private noncomputable def fr150:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr151:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr152:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 5 (.k 64))
private noncomputable def fr153:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr154:FQ.R:=.eq (.v 15) (.sub (.add (.mul 2 (.v 10)) (.v 16)) (.v 4))
private noncomputable def fr155:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr156:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr157:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10))))
private noncomputable def fr158:FQ.R:=.le (.v 15) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr159:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 6 (.k 64))
private noncomputable def fr160:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def fr161:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr162:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr163:FQ.R:=.le (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4))))
private noncomputable def fr164:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 2))
private noncomputable def fr165:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 6)) (.v 3)) (.v 5))
private noncomputable def fr166:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr167:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 6 (.k 64))
private noncomputable def fr168:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr169:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 8))
private noncomputable def fr170:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr171:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr172:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr173:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 4)) (.v 6)) (.v 2))
private noncomputable def fr174:FQ.R:=.le (.v 5) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr175:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr176:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr177:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr178:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr179:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr180:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def fr181:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr182:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr183:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr184:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.v 6)) (.v 16))
private noncomputable def fr186:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def fr187:FQ.R:=.le (.v 8) (.k 189)
private noncomputable def fr188:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr189:FQ.R:=.le (.add (.k 189) (.k 1)) (.v 8)
private noncomputable def fr190:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr191:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr192:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr193:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr194:FQ.R:=.le (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 5))))
private noncomputable def fr195:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 3))
private noncomputable def fr196:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fr197:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr198:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr199:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr200:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr201:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr202:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr203:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr204:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr205:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr206:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr207:FQ.R:=.le (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10))))
private noncomputable def fr208:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr209:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 8)
private noncomputable def fr210:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def fr211:FQ.R:=.le (.v 16) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr212:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def fr213:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def fr214:FQ.R:=.eq (.v 10) (.mul 2 (.k 64))
private noncomputable def fr215:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fr216:FQ.R:=.le (.mul 4 (.k 64)) (.v 10)
private noncomputable def fr217:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1452297203 (.sub (.v 0) (.v 1))) (.mul 1754129611 (.v 1))) (.mul (-1647478201) (.v 2))) (.mul 510369286 (.v 3))) (.mul 850900773 (.sub (.v 4) (.v 5)))) (.mul (-1361263040) (.v 6))) (.mul (-12191001) (.sub (.v 7) (.v 5)))) (.mul 554642103 (.v 8))) (.mul 24766195 (.v 9))) (.mul 139784649 (.v 10))) (.mul 266238200 (.v 11))) (.mul 35239227 (.v 12))) (.mul 44371367 (.v 13))) (.k 0)
private noncomputable def fr218:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr219:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr220:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr221:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr222:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr223:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr224:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr225:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr226:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr227:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr228:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr229:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr230:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr231:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr232:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr233:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr234:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr235:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr236:FQ.R:=.le (.v 7) (.add (.add (.mul 2 (.v 3)) (.v 0)) (.k 1))
private noncomputable def fr237:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr238:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 64)
private noncomputable def fr239:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr240:FQ.R:=.le (.v 6) (.k 219)
private noncomputable def fr241:FQ.R:=.le (.v 7) (.k 3)
private noncomputable def fr242:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr243:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 14)
private noncomputable def fr244:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr245:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr246:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 9)
private noncomputable def fr247:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr248:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr249:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr250:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr251:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr252:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr253:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr254:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 64))
private noncomputable def fr255:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 7))
private noncomputable def fr256:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr257:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr258:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr259:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def fr260:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr261:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr262:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def fr263:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr264:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr265:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr266:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr267:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr268:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr269:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr270:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def fr271:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def fr272:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr273:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr274:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr275:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr276:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr277:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr278:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1452297203 (.sub (.v 0) (.v 1))) (.mul 1754129611 (.v 1))) (.mul (-1647478201) (.v 2))) (.mul 510369286 (.v 3))) (.mul 850900773 (.sub (.v 4) (.v 5)))) (.mul (-1361263040) (.v 6))) (.mul (-12191001) (.sub (.v 7) (.v 5)))) (.mul 554642103 (.v 8))) (.mul 2199970842 (.v 6))) (.mul 24766195 (.v 9))) (.mul 139784649 (.v 10))) (.mul (-806519407) (.v 11))) (.mul 266238200 (.v 12))) (.mul 35239227 (.v 13))) (.mul 44371367 (.v 14))) (.k 0)
private noncomputable def fr279:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def fr280:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr281:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr282:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr283:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr284:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr285:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr286:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr287:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr288:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr289:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr290:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr291:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr292:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr293:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr294:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr295:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def fr296:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr297:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr298:FQ.R:=.le (.v 15) (.mul 2 (.k 64))
private noncomputable def fr299:FQ.R:=.le (.v 15) (.mul 3 (.k 64))
private noncomputable def fr300:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def fr301:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def fr302:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr303:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def fr304:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr305:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 13)
private noncomputable def fr306:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 15))) (.v 14)
private noncomputable def fr307:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def fr308:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr309:FQ.R:=.le (.mul 4 (.v 11)) (.v 15)
private noncomputable def fr310:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr311:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def fr312:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr313:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr314:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr315:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr316:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr317:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr318:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr319:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr320:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 15)) (.v 4))
private noncomputable def fr321:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr322:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr323:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def fr324:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr325:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr326:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr327:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr328:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr329:FQ.R:=.le (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6))))
private noncomputable def fr330:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr331:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr332:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def fr333:FQ.R:=.le (.v 2) (.k 52)
private noncomputable def fr334:FQ.R:=.le (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr335:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr336:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr337:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 5))
private noncomputable def fr338:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def fr339:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr340:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 3)) (.v 5)
private noncomputable def fr341:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 2))
private noncomputable def fr342:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr343:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.mul 6 (.k 64))
private noncomputable def fr344:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 1)
private noncomputable def fr345:FQ.R:=.le (.v 5) (.k 27)
private noncomputable def fr346:FQ.R:=.le (.mul 4 (.add (.k 5) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr347:FQ.R:=.le (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5))))
private noncomputable def fr348:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr349:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 2)
private noncomputable def fr350:FQ.R:=.le (.v 1) (.k 53)
private noncomputable def fr351:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 9)
private noncomputable def fr352:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr353:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr354:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr355:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr356:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr357:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr358:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr359:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def fr360:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr361:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fr362:FQ.R:=.le (.v 9) (.k 48)
private noncomputable def fr363:FQ.R:=.le (.add (.k 48) (.k 1)) (.v 9)
private noncomputable def fr364:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr365:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr366:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr367:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr368:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 4))
private noncomputable def fr369:FQ.R:=.le (.v 9) (.k 97)
private noncomputable def fr370:FQ.R:=.le (.add (.k 97) (.k 1)) (.v 9)
private noncomputable def fr371:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr372:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def fr373:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr374:FQ.R:=.le (.mul 4 (.add (.k 4) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr375:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr376:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fr377:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr378:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 6 (.k 64))
private noncomputable def fr379:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr380:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 0)
private noncomputable def fr381:FQ.R:=.le (.v 1) (.k 44)
private noncomputable def fr382:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def fr383:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr384:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr385:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr386:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr387:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr388:FQ.R:=.le (.v 9) (.k 189)
private noncomputable def fr389:FQ.R:=.le (.add (.k 189) (.k 1)) (.v 9)
private noncomputable def fr390:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr391:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr392:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr393:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr394:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr395:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr396:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr397:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr398:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def fr399:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr400:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1725229676 (.sub (.v 0) (.v 1))) (.mul 1794706506 (.v 1))) (.mul (-1685865437) (.v 2))) (.mul 608532641 (.v 3))) (.mul 784325943 (.sub (.v 4) (.v 5)))) (.mul (-1392851564) (.v 6))) (.mul (-112748181) (.sub (.v 7) (.v 5)))) (.mul 337606866 (.v 8))) (.mul 25340531 (.v 9))) (.mul 146111763 (.v 10))) (.mul 172419405 (.v 11))) (.mul 37982553 (.v 12))) (.mul 43158829 (.v 13))) (.mul 28734901 (.v 14))) (.k 0)
private noncomputable def fr401:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr402:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr403:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr404:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr405:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr406:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr407:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr408:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr409:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr410:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr411:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr412:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr413:FQ.R:=.le (.v 9) (.k 219)
private noncomputable def fr414:FQ.R:=.le (.v 15) (.k 3)
private noncomputable def fr415:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 15)
private noncomputable def fr416:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr417:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr418:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr419:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr420:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1725229676 (.sub (.v 0) (.v 1))) (.mul 1794706506 (.v 1))) (.mul (-1685865437) (.v 2))) (.mul 608532641 (.v 3))) (.mul 784325943 (.sub (.v 4) (.v 5)))) (.mul (-1392851564) (.v 6))) (.mul (-112748181) (.sub (.v 7) (.v 5)))) (.mul 337606866 (.v 8))) (.mul 1602696667 (.v 6))) (.mul 25340531 (.v 9))) (.mul 146111763 (.v 10))) (.mul (-712422213) (.v 11))) (.mul 172419405 (.v 12))) (.mul 37982553 (.v 13))) (.mul 43158829 (.v 14))) (.mul 28734901 (.v 15))) (.k 0)
private noncomputable def fr421:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr422:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr423:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr424:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def fr425:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr426:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def fr427:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def fr428:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr429:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr430:FQ.R:=.le (.mul 0 (.k 64)) (.v 15)
private noncomputable def fr431:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fr432:FQ.R:=.le (.mul 7 (.k 64)) (.v 15)
private noncomputable def fr433:FQ.R:=.le (.mul 15 (.k 64)) (.v 15)
private noncomputable def fr434:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def fr435:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 14)
private noncomputable def fr436:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr437:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 14)
private noncomputable def fr438:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr439:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def fr440:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def fr441:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr442:FQ.R:=.le (.mul 3 (.k 64)) (.v 15)
private noncomputable def fr443:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr444:FQ.R:=.le (.add (.mul 3 (.sub (.v 9) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 8))))
private noncomputable def fr445:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 9)) (.v 2))
private noncomputable def fr446:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def fr447:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def fr448:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.v 9)) (.v 4))) (.mul 18 (.v 7))) (.mul 10 (.v 3))) (.v 6)
private noncomputable def fr449:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul 2 (.k 21))
private noncomputable def fr450:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 3))) (.mul 4 (.k 5))
private noncomputable def fr451:FQ.R:=.le (.v 6) (.k 86)
private noncomputable def fr452:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr453:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr454:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr455:FQ.R:=.le (.v 9) (.k 194)
private noncomputable def fr456:FQ.R:=.le (.add (.k 194) (.k 1)) (.v 9)
private noncomputable def fr457:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr458:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr459:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr460:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr461:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def fr462:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 2)
private noncomputable def fr463:FQ.R:=.le (.v 6) (.k 194)
private noncomputable def fr464:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def fr465:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr466:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr467:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr468:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr469:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr470:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr471:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr125,fr126],[1,1]⟩,⟨[fr178,fr179],[1,1]⟩,⟨[fr179,fr178],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr183,fr179,fr184],[1,1,1]⟩,⟨[fr266,fr178,fr267],[1,2,1]⟩,⟨[fr178,fr266,fr267],[2,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr376,fr377,fr378,fr379,fr380,fr381],[8,(-4),1,4,4,8]⟩]
private theorem frk2:FQ.allOk 5 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr172,fr3,fr204,fr205,fr176,fr206],[2,1,1,1,(-3),1]⟩,⟨[fr5,fr237,fr253,fr254,fr255],[4,4,4,1,4]⟩,⟨[fr5,fr161,fr10,fr162,fr327,fr163,fr166],[3,2,3,4,1,1,6]⟩,⟨[fr172,fr5,fr161,fr162,fr163,fr175,fr352],[5,3,3,4,1,6,3]⟩]
private theorem frk3:FQ.allOk 6 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr5,fr161,fr10,fr162,fr163,fr164,fr165,fr166],[3,3,5,6,1,(-1),1,9]⟩,⟨[fr172,fr161,fr162,fr173,fr174,fr175,fr176,fr177],[3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[fr347,fr348,fr196,fr343,fr175,fr349,fr178,fr350],[4,12,8,(-3),4,4,12,12]⟩,⟨[fr5,fr356,fr162,fr327,fr163,fr357,fr358,fr359],[3,3,4,3,1,2,3,8]⟩,⟨[fr5,fr328,fr371,fr331,fr332,fr200,fr372,fr373],[20,20,4,16,(-5),20,4,12]⟩,⟨[fr5,fr161,fr2,fr135,fr347,fr348,fr382,fr166],[3,3,5,6,1,(-1),1,9]⟩,⟨[fr172,fr161,fr135,fr348,fr204,fr175,fr176,fr177],[3,1,2,(-1),1,3,(-5),(-1)]⟩]
private theorem frk4:FQ.allOk 7 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr20,fr21,fr2,fr5,fr134,fr135,fr136,fr137,fr138],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr20,fr21,fr2,fr5,fr134,fr135,fr136,fr137,fr139],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr20,fr21,fr2,fr5,fr134,fr135,fr137,fr146,fr147],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr193,fr194,fr195,fr196,fr197,fr198,fr199,fr200],[14,4,12,8,(-3),6,6,12]⟩,⟨[fr5,fr236,fr237,fr238,fr239,fr10,fr240,fr241,fr242],[82,40,82,(-10),1,60,2,40,87]⟩,⟨[fr4,fr161,fr238,fr239,fr10,fr240,fr176,fr244,fr245],[5,42,(-10),1,60,2,(-42),80,80]⟩,⟨[fr20,fr21,fr1,fr5,fr314,fr315,fr316,fr317,fr318],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr20,fr21,fr1,fr5,fr314,fr315,fr316,fr317,fr319],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr20,fr21,fr1,fr5,fr314,fr315,fr317,fr323,fr147],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr5,fr161,fr328,fr329,fr330,fr331,fr332,fr333],[12,8,4,4,12,8,(-3),12]⟩,⟨[fr340,fr341,fr342,fr331,fr343,fr175,fr344,fr345,fr178],[3,3,1,10,1,5,28,3,98]⟩,⟨[fr193,fr329,fr330,fr331,fr332,fr198,fr199,fr200],[14,4,12,8,(-3),6,6,12]⟩]
private theorem frk5:FQ.allOk 8 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr5,fr353,fr328,fr329,fr330,fr331,fr332,fr354,fr200,fr355],[3,1,3,1,4,4,(-1),2,4,1]⟩,⟨[fr193,fr458,fr459,fr332,fr460,fr461,fr199,fr462,fr463,fr464],[336,76,152,23,8,8,168,412,16,164]⟩]
private theorem frk6:FQ.allOk 9 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr444,fr445,fr446,fr447,fr448,fr449,fr349,fr417,fr450,fr178,fr451],[55,180,140,(-30),3,70,40,78,54,165,3]⟩]
private theorem frk7:FQ.allOk 10 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr217,fr8,fr3,fr5,fr13,fr9,fr7,fr10,fr132,fr11,fr218,fr67,fr219,fr14,fr15],[2,1109284206,784411915,603664816,532476400,49532390,279569298,602357627,1075061917,602357627,1045106536,14038,(-1020724534),70478454,88742734]⟩,⟨[fr217,fr8,fr3,fr5,fr9,fr7,fr10,fr132,fr11,fr218,fr67,fr219,fr14,fr220,fr17],[2,1109284206,784411915,603664816,49532390,279569298,602357627,1075061917,602357627,1045106536,14038,(-1020724534),70478454,532476400,88742734]⟩,⟨[fr217,fr8,fr64,fr3,fr256,fr5,fr13,fr9,fr221,fr257,fr28,fr50,fr224,fr258,fr259],[4,2218568412,140956908,3718947664,2090241148,1207329632,1064952800,99064780,1677419544,12191001,177485468,6589912804,1118280948,5445052160,2090213072]⟩,⟨[fr217,fr8,fr64,fr3,fr256,fr5,fr13,fr9,fr221,fr257,fr28,fr50,fr224,fr258,fr263],[4,2218568412,140956908,5809160736,28076,1207329632,1064952800,99064780,1677419544,(-510362267),177485468,6589912804,1118280948,5445052160,2090213072]⟩,⟨[fr217,fr8,fr64,fr226,fr20,fr5,fr134,fr13,fr9,fr221,fr227,fr257,fr28,fr224,fr264],[4,2218568412,140956908,3086620618,6658679210,3929869750,2722540118,1064952800,99064780,1677419544,2358431542,850900773,177485468,1118280948,6077379206]⟩,⟨[fr217,fr8,fr64,fr226,fr3,fr5,fr134,fr13,fr9,fr257,fr28,fr50,fr57,fr258,fr268],[3,1663926309,105717681,1045099517,2789210748,1428057511,522560287,798714600,74298585,(-121496821),133114101,2852193455,1677421422,3038689603,419353947]⟩,⟨[fr217,fr8,fr64,fr226,fr3,fr5,fr13,fr9,fr23,fr62,fr257,fr28,fr50,fr258,fr268],[4,2218568412,140956908,2090213072,3718947664,1207329632,1064952800,99064780,146320748,2090241148,12191001,177485468,6589912804,3354839088,559138596]⟩,⟨[fr217,fr8,fr64,fr3,fr5,fr13,fr9,fr7,fr257,fr28,fr55,fr272,fr57,fr273,fr1],[4,2218568412,140956908,5809188812,1207329632,1064952800,99064780,559138596,850900773,177485468,6589912804,2722540118,3354839088,5445052160,6077379206]⟩,⟨[fr217,fr8,fr64,fr3,fr5,fr13,fr9,fr7,fr67,fr257,fr28,fr55,fr57,fr273,fr274],[4,2218568412,140956908,3718947664,1207329632,1064952800,99064780,559138596,2090241148,850900773,177485468,(-945408580),3354839088,5445052160,3354839088]⟩,⟨[fr217,fr8,fr64,fr3,fr5,fr9,fr221,fr40,fr62,fr227,fr67,fr275,fr257,fr220,fr17],[4,2218568412,140956908,5809160736,1207329632,99064780,559138596,479167380,1757394516,5445052160,332846632,3354839088,850900773,1064952800,177485468]⟩,⟨[fr217,fr8,fr64,fr3,fr5,fr13,fr9,fr221,fr40,fr62,fr227,fr67,fr275,fr276,fr277],[4,2218568412,140956908,5809160736,1207329632,1064952800,99064780,559138596,479167380,1757394516,5445052160,332846632,3354839088,850900773,177485468]⟩]
private theorem frk8:FQ.allOk 14 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[3,16218720,40674044,41160162,16071741,1422596,4930079,7803600,740436,10965072,3624979,14766641,(-4930079),1196550,77865,1300599]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[3,16218720,40674044,41160162,16071741,1422596,4930079,740436,10965072,3624979,14766641,(-4930079),1196550,77865,7803600,1300599]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr21,fr22,fr9,fr24,fr60,fr11,fr25,fr27,fr16,fr17],[12,64874880,4786200,311460,266423772,190221532,61647604,14029932,6824574,13341762,987248,44398332,118395828,(-24662717),31214400,5202396]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr21,fr22,fr7,fr9,fr24,fr60,fr11,fr25,fr61,fr17],[12,64874880,4786200,311460,266423772,190221532,61647604,14029932,31214400,6824574,13341762,987248,44398332,118395828,24662717,5202396]⟩,⟨[fr0,fr1,fr18,fr2,fr20,fr5,fr6,fr7,fr8,fr9,fr24,fr62,fr63,fr64,fr28,fr45],[4,21624960,1595400,34543204,15671784,15659168,20335812,10404800,987248,4144442,10475654,13593096,8636101,103820,1734132,54880216]⟩,⟨[fr0,fr1,fr18,fr2,fr3,fr22,fr7,fr8,fr10,fr24,fr40,fr63,fr64,fr28,fr65,fr66],[4,21624960,1595400,34543204,69923888,4676644,10404800,987248,6102532,14620096,11406744,8636101,103820,1734132,19720316,54264720]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr22,fr8,fr10,fr24,fr40,fr67,fr68,fr63,fr16,fr17],[4,21624960,1595400,103820,34543204,15659168,4676644,987248,20926620,14620096,26230832,19720316,34544404,8636101,10404800,1734132]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr22,fr7,fr8,fr10,fr24,fr40,fr67,fr68,fr69,fr70],[4,21624960,1595400,103820,34543204,15659168,4676644,10404800,987248,20926620,14620096,26230832,19720316,34544404,8636101,1734132]⟩,⟨[fr217,fr8,fr64,fr2,fr20,fr21,fr5,fr13,fr9,fr221,fr218,fr222,fr223,fr28,fr224,fr225],[2,1109284206,70478454,7548401986,49774526550,34205046364,603664816,532476400,49532390,838709772,9432218294,838709772,(-1932604187),88742734,559140474,838709772]⟩,⟨[fr217,fr8,fr64,fr226,fr3,fr5,fr13,fr39,fr7,fr10,fr227,fr11,fr223,fr28,fr228,fr229],[12,6655705236,422870724,3162668032,3070494036,3621988896,3194858400,10728638544,1677415788,4120630464,5584590684,7092573864,(-5575408219),532456404,99064780,12214610244]⟩,⟨[fr217,fr8,fr64,fr3,fr20,fr4,fr5,fr13,fr39,fr221,fr11,fr218,fr223,fr28,fr224,fr230],[2,1109284206,70478454,76307792,1407109908,619168913,603664816,532476400,247661950,771106941,67602831,2531092274,(-502846593),88742734,491537643,24766195]⟩,⟨[fr217,fr8,fr64,fr226,fr3,fr20,fr5,fr13,fr39,fr7,fr10,fr11,fr218,fr223,fr28,fr231],[2,1109284206,70478454,371478887,571631692,1159476034,603664816,532476400,742985850,279569298,1677419544,1677419544,549796674,(-502846593),88742734,24766195]⟩,⟨[fr217,fr8,fr64,fr20,fr45,fr5,fr13,fr7,fr221,fr132,fr11,fr218,fr223,fr28,fr232,fr233],[2,1109284206,70478454,1749874376,28076,603664816,532476400,213280273,66289025,76279716,734280889,1788134500,(-502846593),88742734,371478887,24766195]⟩,⟨[fr217,fr8,fr64,fr21,fr4,fr5,fr13,fr39,fr221,fr223,fr28,fr224,fr234,fr1,fr50,fr235],[2,1109284206,70478454,116881384,741244518,603664816,532476400,1981295600,838709772,(-502846593),88742734,559140474,24766195,440851126,3178075018,2598695105]⟩,⟨[fr217,fr8,fr64,fr226,fr5,fr13,fr39,fr221,fr227,fr223,fr28,fr224,fr228,fr234,fr50,fr243],[300,166392630900,10571768100,331006380895,90549722400,79871460000,326336611290,125806465800,59900012670,(-73222733320),13311410100,83871071100,440851126,3053652561,434343447630,88657173300]⟩,⟨[fr217,fr8,fr64,fr3,fr20,fr5,fr13,fr39,fr221,fr218,fr223,fr28,fr224,fr234,fr1,fr246],[150,83196315450,5285884050,13653482004,161257041470,45274861200,39935730000,1123040,62903232900,204189385810,(-19138988605),6655705050,41935535550,14038,125806185040,3714901174]⟩,⟨[fr217,fr8,fr64,fr3,fr20,fr5,fr13,fr39,fr7,fr10,fr11,fr223,fr28,fr228,fr234,fr247],[590,327238840770,20791143930,355584614990,579792479230,178081120720,157080538000,82970543510,82472942910,1056965852340,775902308910,(-129765239065),26179106530,3714901174,1733675764,427184093930]⟩,⟨[fr217,fr8,fr64,fr226,fr3,fr5,fr13,fr39,fr7,fr10,fr227,fr11,fr218,fr223,fr28,fr248],[2,1109284206,70478454,540307121,898127358,603664816,532476400,1733633650,279569298,686771744,821819566,1182095644,54472774,(-502846593),88742734,24766195]⟩,⟨[fr217,fr8,fr64,fr2,fr20,fr21,fr4,fr45,fr5,fr13,fr249,fr11,fr218,fr223,fr28,fr250],[6,3327852618,211435362,1605635509,10594974713,1603369825,1409196923,334976702,1810994448,1597429200,102002287,2283154901,7155082146,(-1435507333),266228202,46594883]⟩,⟨[fr217,fr8,fr64,fr2,fr20,fr21,fr4,fr5,fr249,fr251,fr11,fr218,fr222,fr223,fr220,fr17],[8,4437136824,281913816,362273363,14297075626,5088835690,162886988,2414659264,58344911,46594883,3634408386,7559624386,58344911,(-1603377224),2129905600,354970936]⟩,⟨[fr217,fr8,fr64,fr2,fr20,fr21,fr4,fr5,fr13,fr249,fr251,fr11,fr218,fr222,fr252,fr17],[8,4437136824,281913816,362273363,14297075626,5088835690,162886988,2414659264,2129905600,58344911,46594883,3634408386,7559624386,58344911,1603377224,354970936]⟩,⟨[fr217,fr8,fr64,fr226,fr3,fr5,fr134,fr13,fr9,fr221,fr257,fr28,fr50,fr224,fr265,fr232],[6,3327852618,211435362,8167578240,5578421496,2856115022,1045120574,1597429200,148597170,2516129316,2795695961,266228202,5704386910,1677421422,12154758412,6077379206]⟩,⟨[fr217,fr8,fr64,fr226,fr3,fr5,fr134,fr13,fr221,fr257,fr28,fr50,fr224,fr265,fr232,fr231],[4,2218568412,140956908,5197390210,1143263384,2069184648,861855016,1064952800,1677419544,1905074299,177485468,3142492740,1118280948,9919359908,4216694104,49532390]⟩,⟨[fr217,fr8,fr64,fr226,fr3,fr5,fr134,fr13,fr221,fr257,fr28,fr50,fr224,fr265,fr232,fr234],[6,3327852618,211435362,7796085315,971909226,3351438922,1540444474,1597429200,2516129316,3291019861,266228202,3723091310,1677421422,16117349612,5086731406,74298585]⟩,⟨[fr217,fr8,fr64,fr226,fr3,fr5,fr134,fr13,fr221,fr257,fr28,fr50,fr224,fr265,fr232,fr248],[12,6655705236,422870724,15592170630,457846752,7198201744,3576212848,3194858400,5032258632,6705870697,532456404,5464887020,3354842844,31739375324,10668786712,148597170]⟩,⟨[fr217,fr8,fr64,fr226,fr5,fr13,fr62,fr227,fr257,fr28,fr50,fr250,fr269,fr270,fr258,fr271],[4,2218568412,140956908,1351245636,1207329632,1064952800,8034127948,2224939136,507514901,177485468,4364973668,99064780,3221881772,495323900,1373543488,1224027444]⟩,⟨[fr278,fr95,fr3,fr21,fr256,fr5,fr134,fr14,fr9,fr221,fr40,fr279,fr220,fr74,fr280,fr281],[1,35239227,1118409866,200865921,485987284,314023409,12191001,266238200,24766195,139784649,559140474,554642103,1449924242,838707802,44371367,850900773]⟩,⟨[fr278,fr95,fr2,fr3,fr5,fr134,fr14,fr9,fr221,fr40,fr279,fr220,fr74,fr284,fr85,fr281],[3,105717681,1341351373,925293178,1428057511,522560287,798714600,74298585,419353947,1677421422,1663926309,5321747294,1174772033,121496821,133114101,3038689603]⟩,⟨[fr278,fr2,fr3,fr5,fr14,fr9,fr221,fr40,fr279,fr220,fr74,fr286,fr287,fr288,fr15,fr85],[8,3228563470,11964114848,3459779838,2129905600,198129560,1118277192,4473123792,4437136824,5739780318,4526219520,1045120574,7754798750,(-498178285),281913816,354970936]⟩,⟨[fr278,fr8,fr3,fr4,fr5,fr134,fr14,fr9,fr7,fr10,fr62,fr132,fr74,fr300,fr301,fr115],[1,554642103,1768444718,90894378,314023409,12191001,266238200,24766195,139784649,407283907,485987284,760006395,1598714197,806519407,35239227,44371367]⟩,⟨[fr278,fr8,fr95,fr2,fr3,fr5,fr134,fr14,fr9,fr7,fr74,fr300,fr146,fr97,fr153,fr57],[3,1663926309,105717681,2702619554,5641404203,1428057511,522560287,798714600,74298585,419353947,2852193455,2419558221,(-121496821),133114101,3038689603,2516129316]⟩,⟨[fr278,fr8,fr5,fr14,fr74,fr300,fr335,fr15,fr85,fr171,fr50,fr57,fr338,fr346,fr351,fr339],[4,2218568412,1207329632,1064952800,3354831208,3226077628,12191001,140956908,177485468,3354839088,3235081596,2236561896,2090241148,559138596,99064780,9164020020]⟩]
private theorem frk9:FQ.allOk 15 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr400,fr8,fr3,fr5,fr134,fr13,fr9,fr7,fr10,fr132,fr11,fr218,fr219,fr14,fr15,fr45],[2,675213732,908045977,138960680,7020,344838810,50681062,292223526,243317833,1099851731,243310813,1442540584,(-1217051242),75965106,86317658,57469802]⟩,⟨[fr400,fr8,fr3,fr5,fr134,fr9,fr7,fr10,fr132,fr11,fr218,fr219,fr14,fr15,fr220,fr85],[2,675213732,908045977,138960680,7020,50681062,292223526,243317833,1099851731,243310813,1442540584,(-1217051242),75965106,86317658,344838810,57469802]⟩,⟨[fr400,fr8,fr64,fr226,fr3,fr5,fr134,fr13,fr9,fr257,fr95,fr215,fr258,fr50,fr57,fr268],[12,4051282392,455790636,5770162336,12047386248,3718845248,2885123288,2069032860,304086372,(-383036279),517905948,344818812,10944056432,8689892092,4552250832,1753341156]⟩,⟨[fr400,fr8,fr64,fr3,fr256,fr5,fr13,fr9,fr7,fr257,fr95,fr215,fr258,fr50,fr57,fr259],[4,1350427464,151930212,4015795416,2885123288,277907320,689677620,101362124,584447052,112748181,172635316,114939604,5571406256,6743461748,2686311048,2885095208]⟩,⟨[fr400,fr8,fr64,fr3,fr5,fr13,fr9,fr7,fr275,fr257,fr95,fr215,fr258,fr50,fr57,fr263],[4,1350427464,151930212,6900890624,277907320,689677620,101362124,584447052,28080,(-608525621),172635316,114939604,5571406256,6743461748,2686311048,2885123288]⟩,⟨[fr400,fr8,fr64,fr20,fr5,fr134,fr13,fr9,fr7,fr227,fr257,fr95,fr215,fr57,fr264,fr417],[12,4051282392,455790636,46373133364,13306046920,12472324960,2069032860,304086372,1753341156,16714218768,2352977829,517905948,344818812,8058933144,20531258104,8230346912]⟩,⟨[fr400,fr8,fr64,fr226,fr3,fr5,fr13,fr9,fr7,fr257,fr95,fr215,fr50,fr57,fr264,fr418],[4,1350427464,151930212,5571406256,6900918704,277907320,689677620,101362124,584447052,784325943,172635316,114939604,6743461748,2686311048,2686311048,5571434336]⟩,⟨[fr400,fr8,fr64,fr226,fr3,fr5,fr13,fr9,fr62,fr257,fr95,fr215,fr258,fr50,fr269,fr268],[4,1350427464,151930212,2885095208,4015795416,277907320,689677620,101362124,2885123288,112748181,172635316,114939604,2686311048,6743461748,1367706344,584447052]⟩,⟨[fr400,fr8,fr64,fr3,fr5,fr13,fr9,fr7,fr257,fr95,fr215,fr55,fr272,fr57,fr273,fr1],[4,1350427464,151930212,6900918704,277907320,689677620,101362124,584447052,784325943,172635316,114939604,6743461748,2785717168,2686311048,5571406256,5472028216]⟩,⟨[fr400,fr8,fr64,fr3,fr5,fr13,fr9,fr7,fr67,fr257,fr95,fr215,fr55,fr57,fr273,fr274],[4,1350427464,151930212,4015795416,277907320,689677620,101362124,584447052,2885123288,784325943,172635316,114939604,(-1713095876),2686311048,5571406256,2686311048]⟩,⟨[fr400,fr8,fr64,fr72,fr226,fr3,fr5,fr134,fr9,fr221,fr62,fr227,fr275,fr257,fr220,fr85],[12,4051282392,455790636,517905948,1954658900,17380306628,2201428304,1367706344,304086372,1753341156,4552250832,14759559868,9426639488,2352977829,2069032860,344818812]⟩,⟨[fr400,fr8,fr64,fr72,fr226,fr3,fr5,fr134,fr13,fr9,fr221,fr62,fr227,fr275,fr276,fr280],[12,4051282392,455790636,517905948,1954658900,17380306628,2201428304,1367706344,2069032860,304086372,1753341156,4552250832,14759559868,9426639488,2352977829,344818812]⟩]
private theorem frk10:FQ.allOk 15 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr21,fr22,fr7,fr8,fr23,fr24,fr25,fr26,fr27,fr28,fr29],[4,21624960,1595400,103820,244257742,1011714322,692501114,4676644,10404800,987248,5304212,14620096,192442336,17272202,(-39474483),1734132,17272202]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr21,fr4,fr22,fr7,fr30,fr11,fr25,fr26,fr31,fr27,fr28,fr32],[36,194624640,14358600,934380,617284026,54503644,115749210,42089796,93643200,1575184,118899578,149370188,38125424,409366896,(-120621559),15607188,7310048]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr21,fr4,fr22,fr7,fr33,fr11,fr34,fr35,fr36,fr28,fr37,fr38],[108,583873920,43075800,2803140,1769460998,201315348,242803974,126269388,280929600,133278480,156781014,562486836,1380281376,(-368165413),46821564,1575184,21930144]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr22,fr7,fr39,fr9,fr10,fr40,fr11,fr36,fr28,fr37,fr41],[6,32437440,2393100,155730,91290812,7185246,7014966,15607200,51793554,21930144,46690590,24491424,37007886,(-27130837),2601198,493624,59197914]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr20,fr4,fr22,fr7,fr39,fr24,fr34,fr36,fr28,fr42,fr43],[4,21624960,1595400,103820,86349080,14662644,23131568,14799444,4676644,10404800,4936240,17272202,49337756,(-9866319),1734132,2652106,493624]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr22,fr7,fr39,fr9,fr10,fr11,fr34,fr36,fr28,fr44],[4,21624960,1595400,103820,69847056,24535124,11556508,4676644,10404800,14808720,14620096,11431388,22987896,9847836,(-9866319),1734132,493624]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr45,fr22,fr7,fr24,fr34,fr46,fr36,fr28,fr42,fr47,fr48],[4,21624960,1595400,103820,81476602,23259092,12299443,4676644,10404800,17272202,44465278,2363201,(-9866319),1734132,2652106,73038,493624]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr22,fr7,fr39,fr24,fr36,fr28,fr42,fr49,fr50,fr51],[2,10812480,797700,51910,18505662,4850880,12335962,2338322,5202400,19744960,8636101,(-6170300),867066,1326053,246812,32835732,4948562]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr22,fr7,fr24,fr27,fr28,fr52,fr42,fr53,fr50,fr54],[54,291936960,21537900,1401570,489780394,545617920,333070974,63134694,140464800,233174727,1234060,23410782,3948992,35803431,740436,886564764,458737626]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr22,fr7,fr9,fr27,fr28,fr52,fr53,fr55,fr56,fr57,fr58],[300,1621872000,119655000,7786500,2763477895,3540919140,350748300,780360000,1096507200,(-715231115),130059900,4948562,29598957,4925359800,2293688130,2590830300,6437770560]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr22,fr7,fr39,fr9,fr10,fr40,fr11,fr36,fr28,fr37,fr59],[240,1297497600,95724000,6229200,3700964075,879388980,280598640,624288000,2071742160,877205760,1867623600,979656960,1480315440,(-591917530),104047920,12322,29598957]⟩,⟨[fr71,fr64,fr72,fr3,fr21,fr22,fr13,fr8,fr9,fr24,fr62,fr73,fr16,fr74,fr75,fr76],[1,398850,25955,20332658,7782015,1169161,2601200,246812,1802013,1853011,4930079,5406240,14502229,8635851,433533,8636101]⟩,⟨[fr71,fr64,fr72,fr2,fr3,fr5,fr83,fr13,fr8,fr24,fr40,fr73,fr16,fr74,fr84,fr85,fr76],[12,4786200,311460,1409720,143507612,5690384,19720316,31214400,2961744,43860288,15912636,64874880,213467380,102220492,4930079,5202396,123353528]⟩,⟨[fr71,fr72,fr2,fr3,fr5,fr83,fr13,fr8,fr24,fr40,fr73,fr16,fr74,fr87,fr88,fr14,fr85],[12,311460,1409720,266861140,5690384,19720316,31214400,2961744,43860288,15912636,64874880,90113852,102220492,123353528,(-4930079),4786200,5202396]⟩,⟨[fr71,fr1,fr2,fr3,fr5,fr83,fr13,fr8,fr9,fr10,fr110,fr99,fr111,fr112,fr113,fr114,fr115],[3,16218720,25907553,25088421,1422596,4930079,7803600,740436,10965072,6235179,16071741,(-4930079),14766641,24528639,1196550,77865,1300599]⟩,⟨[fr71,fr1,fr64,fr2,fr3,fr5,fr83,fr13,fr8,fr9,fr74,fr112,fr152,fr15,fr97,fr153,fr57],[12,64874880,4786200,108850612,282773776,5690384,19720316,31214400,2961744,43860288,118133128,98114556,(-4930079),311460,5202396,123353528,103633212]⟩,⟨[fr217,fr8,fr64,fr226,fr3,fr5,fr13,fr9,fr221,fr260,fr257,fr28,fr50,fr224,fr229,fr261,fr262],[4,2218568412,140956908,5445052160,5809188812,1207329632,1064952800,99064780,1677419544,2090241148,(-1032929573),177485468,6589912804,1118280948,2090241148,2090241148,7535321384]⟩,⟨[fr278,fr95,fr2,fr3,fr20,fr77,fr5,fr134,fr14,fr9,fr7,fr79,fr279,fr220,fr282,fr280,fr283],[10,352392270,8387078020,3219989954,1391559998,3281679966,6785984772,3767660692,2662382000,247661950,1397846490,2795699240,5546421030,9635985372,607907131,443713670,6077379206]⟩,⟨[fr278,fr95,fr2,fr3,fr20,fr5,fr134,fr14,fr9,fr7,fr10,fr79,fr279,fr220,fr285,fr85,fr283],[10,352392270,8387078020,3219989954,4673239964,6785984772,3767660692,2662382000,247661950,1397846490,9845039898,6077379206,5546421030,9635985372,607907131,443713670,6077379206]⟩,⟨[fr278,fr95,fr3,fr5,fr14,fr289,fr221,fr40,fr79,fr279,fr220,fr74,fr287,fr91,fr290,fr291,fr85],[2,70478454,3644830550,603664816,532476400,49532390,279569298,969683778,49532390,1109284206,426743136,2275740234,930497744,548792240,1639509254,354249423,88742734]⟩,⟨[fr278,fr8,fr3,fr5,fr134,fr14,fr9,fr23,fr221,fr40,fr220,fr74,fr294,fr15,fr295,fr97,fr296],[6,3327852618,4533289102,2856115022,1045120574,1597429200,148597170,2682702746,838707894,672140098,7315641970,5032246812,(-971974568),211435362,3038689603,266228202,3038689603]⟩,⟨[fr278,fr8,fr3,fr5,fr134,fr14,fr9,fr23,fr221,fr40,fr220,fr74,fr294,fr298,fr297,fr104,fr296],[6,3327852618,4533289102,2856115022,1045120574,1597429200,148597170,2682702746,838707894,672140098,7315641970,5032246812,(-971974568),3038689603,211435362,266228202,3038689603]⟩,⟨[fr278,fr8,fr3,fr5,fr134,fr14,fr9,fr23,fr221,fr40,fr220,fr74,fr294,fr299,fr297,fr108,fr296],[6,3327852618,4533289102,2856115022,1045120574,1597429200,148597170,2682702746,838707894,672140098,7315641970,5032246812,(-971974568),3038689603,211435362,266228202,3038689603]⟩,⟨[fr278,fr3,fr5,fr134,fr14,fr9,fr23,fr221,fr40,fr279,fr74,fr294,fr305,fr304,fr306,fr296,fr307],[6,4533289102,2856115022,1045120574,1597429200,148597170,2682702746,838707894,672140098,3327852618,5032246812,(-971974568),211435362,1464303240,266228202,3038689603,2294797837]⟩,⟨[fr278,fr3,fr4,fr5,fr134,fr14,fr9,fr7,fr10,fr62,fr132,fr74,fr304,fr306,fr308,fr309,fr310],[1,1768444718,90894378,314023409,12191001,266238200,24766195,139784649,407283907,485987284,760006395,1598714197,244050540,44371367,35239227,88742734,(-554642103)]⟩,⟨[fr278,fr3,fr4,fr5,fr134,fr14,fr9,fr7,fr10,fr62,fr132,fr74,fr306,fr308,fr309,fr311,fr312],[1,1768444718,90894378,314023409,12191001,266238200,24766195,139784649,407283907,485987284,760006395,1598714197,44371367,35239227,88742734,(-59169839),184880701]⟩,⟨[fr278,fr3,fr256,fr5,fr134,fr14,fr9,fr7,fr221,fr132,fr279,fr74,fr294,fr306,fr296,fr308,fr313],[2,3181918500,868065260,662683254,59018438,532476400,49532390,131593049,147976249,1381467046,621183126,3058882650,(-34636436),88742734,177485468,70478454,488101080]⟩,⟨[fr278,fr8,fr20,fr77,fr5,fr134,fr14,fr9,fr7,fr79,fr220,fr74,fr136,fr320,fr288,fr15,fr85],[2,1109284206,5050945730,1043238259,2131001486,1527336670,532476400,49532390,279569298,559139848,1591717400,1677415604,1934511329,(-1602378107),508483692,70478454,88742734]⟩,⟨[fr278,fr8,fr95,fr2,fr3,fr20,fr77,fr5,fr134,fr14,fr9,fr7,fr79,fr220,fr320,fr321,fr104],[10,5546421030,352392270,8387078020,3219989954,1391559998,3281679966,6785984772,3767660692,2662382000,247661950,1397846490,2795699240,4089564342,(-6077379206),607907131,443713670]⟩,⟨[fr278,fr8,fr2,fr3,fr20,fr77,fr5,fr134,fr14,fr9,fr7,fr79,fr220,fr320,fr322,fr15,fr145],[10,5546421030,8387078020,3219989954,1391559998,3281679966,6785984772,3767660692,2662382000,247661950,1397846490,2795699240,4089564342,(-6077379206),607907131,352392270,443713670]⟩,⟨[fr278,fr8,fr95,fr3,fr5,fr14,fr9,fr10,fr221,fr79,fr220,fr324,fr320,fr146,fr97,fr150,fr151],[6,3327852618,211435362,33629266,6151071424,1597429200,148597170,259302918,838707894,1204715254,1910391042,2170038488,(-3374753742),319465315,266228202,7202285300,7655074936]⟩,⟨[fr278,fr8,fr95,fr2,fr3,fr5,fr134,fr14,fr9,fr23,fr40,fr220,fr320,fr146,fr97,fr325,fr326],[10,5546421030,352392270,8387078020,3219989954,6785984772,3767660692,2662382000,247661950,6982958478,1404139242,4089564342,(-6077379206),607907131,443713670,1397846490,6077379206]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr278,fr8,fr5,fr14,fr334,fr320,fr300,fr335,fr15,fr85,fr336,fr170,fr171,fr50,fr57,fr337,fr178],[6,3327852618,1810994448,1597429200,3769402024,12051191922,13863892190,(-2251525629),211435362,266228202,148597170,9544634686,13090921618,9884869206,7218369264,1836041166,2594422854]⟩,⟨[fr278,fr8,fr5,fr14,fr74,fr320,fr300,fr335,fr15,fr85,fr336,fr171,fr50,fr57,fr338,fr337,fr339],[2,1109284206,603664816,532476400,1925077554,247661950,2108362714,191841963,70478454,88742734,49532390,1182095644,1369878848,2406123088,3769402024,612013722,4829671960]⟩,⟨[fr278,fr8,fr5,fr14,fr289,fr74,fr320,fr300,fr335,fr15,fr85,fr171,fr50,fr57,fr338,fr346,fr339],[2,1109284206,603664816,532476400,49532390,1726947994,49532390,1712103594,43244793,70478454,88742734,1578354764,1568008408,1118280948,1589976864,279569298,3096038310]⟩,⟨[fr278,fr8,fr3,fr77,fr5,fr14,fr289,fr300,fr335,fr15,fr85,fr170,fr171,fr50,fr57,fr346,fr203],[4,2218568412,2738180632,99064780,1207329632,1064952800,99064780,3226077628,111255781,140956908,177485468,3453895988,6412475956,6589912804,2236561896,559138596,3279018508]⟩,⟨[fr278,fr8,fr20,fr5,fr14,fr289,fr74,fr320,fr360,fr300,fr335,fr15,fr85,fr336,fr57,fr361,fr151],[72,39934231416,33139738376,21731933376,19169150400,1224027444,151758168848,4019720424,43675743340,240811811512,(-51360450839),2537224344,3194738424,559138596,54795717624,136537451372,96023406076]⟩,⟨[fr278,fr8,fr21,fr5,fr14,fr289,fr74,fr320,fr300,fr335,fr15,fr85,fr336,fr181,fr57,fr362,fr203],[744,412653724632,81008543644,224563311552,198081220800,74394609696,1144715237900,103283437156,806617313120,79730104053,26217984888,33012297048,5777765492,417433196056,566222415448,61746326108,1524902662244]⟩,⟨[fr278,fr8,fr20,fr5,fr14,fr74,fr320,fr360,fr300,fr335,fr15,fr85,fr336,fr181,fr57,fr363,fr361],[48,26622820944,222117065548,14487955584,12779433600,301196019196,1863795320,74181256988,339165550128,(-91182432733),1691482896,2129825616,372759064,110711735404,36530478416,816018296,325321642644]⟩,⟨[fr278,fr8,fr20,fr5,fr14,fr23,fr74,fr320,fr360,fr300,fr335,fr15,fr85,fr336,fr368,fr361,fr151],[6,3327852618,5549707376,1810994448,1597429200,7218369264,15434576582,742985850,4829671960,25643775982,(-5461564061),211435362,266228202,148597170,1836041166,12840153728,8375958892]⟩,⟨[fr278,fr8,fr2,fr3,fr5,fr14,fr23,fr40,fr320,fr300,fr335,fr15,fr85,fr336,fr368,fr369,fr203],[20,11092842060,25161253760,29045944060,6036648160,5324764000,21846153604,32949564020,8387097720,32904583580,6351278295,704784540,887427340,1677419544,27397858812,1182095644,102709280660]⟩,⟨[fr278,fr8,fr20,fr5,fr14,fr23,fr74,fr320,fr360,fr300,fr335,fr15,fr85,fr336,fr181,fr370,fr361],[48,26622820944,222117065548,14487955584,12779433600,36530478416,301196019196,1863795320,74181256988,339165550128,(-91182432733),1691482896,2129825616,372759064,110711735404,816018296,325321642644]⟩,⟨[fr278,fr8,fr2,fr3,fr5,fr14,fr40,fr320,fr300,fr335,fr15,fr85,fr336,fr269,fr326,fr368,fr203],[4,2218568412,3850155108,5809188812,1207329632,1064952800,6589912804,(-686771744),1852534140,679207837,140956908,177485468,99064780,1777666628,1182095644,1224027444,8720899692]⟩,⟨[fr278,fr8,fr5,fr14,fr289,fr40,fr74,fr320,fr360,fr300,fr335,fr15,fr85,fr269,fr374,fr151,fr375],[10,5546421030,3018324080,2662382000,247661950,15370349270,1104432740,247661950,1589976864,14920425426,(-1771247115),352392270,443713670,9778944530,1397846490,9481750684,10710260958]⟩,⟨[fr278,fr8,fr3,fr5,fr14,fr289,fr40,fr320,fr300,fr335,fr15,fr85,fr336,fr269,fr203,fr151,fr150],[6,3327852618,5551712321,1810994448,1597429200,102002287,9884869206,334976702,5509069846,269519028,211435362,266228202,46594883,5318559404,6820105444,9729528742,5367223514]⟩,⟨[fr278,fr8,fr2,fr3,fr5,fr14,fr289,fr40,fr320,fr300,fr335,fr15,fr85,fr269,fr374,fr203,fr153],[2,1109284206,3305302758,1369090316,603664816,532476400,49532390,3294956402,49532390,1712103594,43244793,70478454,88742734,2176675454,279569298,1589976864,1578354764]⟩,⟨[fr278,fr8,fr5,fr14,fr221,fr79,fr320,fr300,fr335,fr15,fr85,fr224,fr383,fr384,fr170,fr171,fr50],[2,1109284206,603664816,532476400,724248084,76307792,1103561266,3820161346,(-502846593),70478454,88742734,444678786,932207108,24766195,3541829820,5503516988,2286441502]⟩,⟨[fr278,fr8,fr2,fr3,fr5,fr14,fr221,fr320,fr300,fr335,fr15,fr85,fr224,fr384,fr181,fr50,fr385],[2,1109284206,6435724096,1864414216,603664816,532476400,838709772,2035768374,5684575562,(-502846593),70478454,88742734,559140474,24766195,4758308492,3294956402,1788106424]⟩,⟨[fr278,fr8,fr5,fr14,fr221,fr74,fr320,fr300,fr335,fr15,fr85,fr224,fr386,fr181,fr50,fr387,fr388],[62,34387810386,18713609296,16506768400,26000002932,41405594048,94442238322,238888679878,(-39207871703),2184832074,2751024754,17333354694,63145090552,52550800876,60738054414,3129714777,4723925464]⟩,⟨[fr278,fr8,fr3,fr5,fr14,fr221,fr320,fr300,fr335,fr15,fr85,fr224,fr386,fr181,fr50,fr390,fr391],[2,1109284206,3770755048,603664816,532476400,838709772,1141715162,3896469138,(-502846593),70478454,88742734,559140474,1847223628,2076148856,4248126818,457846516,24766195]⟩,⟨[fr278,fr8,fr3,fr5,fr14,fr7,fr74,fr320,fr300,fr335,fr15,fr85,fr384,fr181,fr55,fr56,fr57],[2,1109284206,8300138312,603664816,532476400,279569298,6435724096,2035768374,5684575562,(-502846593),70478454,88742734,24766195,4758308492,(-3140767694),1788106424,1677419544]⟩,⟨[fr278,fr8,fr3,fr77,fr5,fr14,fr221,fr320,fr300,fr335,fr15,fr85,fr224,fr390,fr392,fr50,fr203],[8,4437136824,14167319280,686775684,2414659264,2129905600,3354839088,(-3050959092),350237072,1625829577,281913816,354970936,2236561896,1373535608,99064780,16534656816,14548863796]⟩,⟨[fr278,fr8,fr2,fr20,fr5,fr14,fr221,fr74,fr334,fr320,fr300,fr335,fr15,fr85,fr224,fr393,fr394],[2,1109284206,2616158856,974222694,603664816,532476400,838709772,4269179096,2044531104,5199159618,3833233634,(-750508543),70478454,88742734,559140474,1182095644,49532390]⟩,⟨[fr278,fr8,fr95,fr2,fr20,fr5,fr14,fr289,fr221,fr79,fr74,fr334,fr320,fr395,fr300,fr396,fr85],[6,3327852618,211435362,4529806438,3008361918,1810994448,1597429200,148597170,838707894,1118280948,1780940592,1129903048,2420025366,2498502396,5159554982,1062748269,266228202]⟩,⟨[fr278,fr8,fr95,fr2,fr20,fr5,fr14,fr289,fr221,fr79,fr74,fr334,fr320,fr395,fr300,fr85,fr397],[6,3327852618,211435362,4529806438,3008361918,1810994448,1597429200,148597170,838707894,1118280948,1780940592,1129903048,2420025366,2498502396,5159554982,266228202,1062748269]⟩,⟨[fr278,fr95,fr2,fr3,fr5,fr134,fr14,fr9,fr7,fr10,fr79,fr74,fr334,fr320,fr398,fr310,fr215],[6,211435362,5161399414,2775492780,3342102306,1531107858,1597429200,148597170,838707894,4812791103,3281683245,478754529,607907131,(-1457961852),(-3836288404),(-3327852618),266228202]⟩,⟨[fr278,fr95,fr2,fr3,fr5,fr134,fr14,fr9,fr7,fr10,fr79,fr74,fr334,fr320,fr311,fr312,fr215],[6,211435362,5161399414,2775492780,3342102306,1531107858,1597429200,148597170,838707894,4812791103,3281683245,478754529,607907131,(-1457961852),(-2727004198),1109284206,266228202]⟩,⟨[fr278,fr95,fr2,fr3,fr5,fr134,fr14,fr9,fr7,fr10,fr79,fr74,fr334,fr320,fr399,fr313,fr215],[6,211435362,5161399414,2775492780,3342102306,1531107858,1597429200,148597170,838707894,4812791103,3281683245,478754529,607907131,(-1457961852),508435786,3327852618,266228202]⟩,⟨[fr400,fr8,fr64,fr72,fr2,fr20,fr5,fr13,fr9,fr23,fr221,fr227,fr401,fr402,fr223,fr215,fr403],[4,1350427464,151930212,172635316,49511641384,46996430368,277907320,689677620,101362124,1517416944,584447052,53739892116,1343155524,16316678528,(-3294843689),114939604,1343155524]⟩,⟨[fr400,fr8,fr64,fr72,fr20,fr4,fr5,fr13,fr289,fr79,fr227,fr11,fr218,fr402,fr223,fr215,fr336],[12,4051282392,455790636,517905948,9820073490,2782211432,833721960,2069032860,206678530,693717740,2684261062,2501850752,10834389214,6145593530,(-3213033403),344818812,97407842]⟩,⟨[fr400,fr8,fr64,fr72,fr20,fr4,fr5,fr13,fr79,fr227,fr11,fr218,fr402,fr223,fr215,fr404,fr336],[36,12153847176,1367371908,1553717844,26153363990,2146278396,2501165880,6207098580,4561295580,13013067906,3785338716,30849739402,25050493550,(-10465814329),1034456436,206678530,292223526]⟩,⟨[fr400,fr8,fr64,fr72,fr226,fr3,fr5,fr13,fr405,fr7,fr10,fr227,fr11,fr223,fr215,fr404,fr406],[12,4051282392,455790636,517905948,995092328,8253659532,833721960,2069032860,13216665444,1753341156,1977205704,10194246396,5018069424,(-6523493489),344818812,101362124,14737097304]⟩,⟨[fr400,fr8,fr64,fr72,fr2,fr3,fr20,fr4,fr5,fr13,fr405,fr221,fr218,fr223,fr215,fr224,fr407],[4,1350427464,151930212,172635316,607986062,366758952,4094891028,659068568,277907320,689677620,506810620,1343155524,5925987008,(-1115343261),114939604,758708472,50681062]⟩,⟨[fr400,fr8,fr64,fr72,fr226,fr3,fr5,fr13,fr405,fr7,fr10,fr132,fr11,fr218,fr223,fr215,fr408],[4,1350427464,151930212,172635316,760187850,194297970,277907320,689677620,1520431860,584447052,1500228826,1186082222,1500228826,1871502048,(-1115343261),114939604,50681062]⟩]
private theorem frk12:FQ.allOk 16 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr400,fr8,fr64,fr72,fr20,fr77,fr5,fr13,fr409,fr221,fr132,fr218,fr223,fr215,fr224,fr410,fr411],[4,1350427464,151930212,172635316,2067760868,56160,277907320,689677620,545686846,1159804128,366702792,4405611308,(-1115343261),114939604,575357076,760187850,50681062]⟩,⟨[fr400,fr8,fr64,fr72,fr5,fr13,fr405,fr221,fr227,fr223,fr215,fr224,fr412,fr1,fr413,fr50,fr414],[116,39162396456,4405976148,5006424164,8059312280,20000650980,209940568432,38951510196,145426435104,(-49936139229),3333248516,22002545688,3228869264,110063580488,3518236932,50133955588,48368972688]⟩,⟨[fr400,fr8,fr64,fr72,fr226,fr5,fr13,fr405,fr221,fr227,fr223,fr215,fr404,fr224,fr412,fr50,fr415],[300,101282059800,11394765900,12947648700,398332436870,20843049000,51725821500,356299760640,100736664300,712309620,(-83261393495),8620470300,77870216,56903135400,3684274326,505047321480,62725867800]⟩,⟨[fr400,fr8,fr64,fr72,fr3,fr20,fr5,fr13,fr405,fr221,fr218,fr223,fr215,fr224,fr412,fr1,fr246],[20,6752137320,759651060,863176580,6647343216,21996735100,1389536600,3448388100,149760,6715777620,27857021920,(-3042681925),574698020,3793542360,1872,13431517800,506806876]⟩,⟨[fr400,fr8,fr64,fr72,fr3,fr20,fr5,fr13,fr405,fr7,fr10,fr11,fr223,fr215,fr404,fr412,fr247],[236,79675220376,8963882508,10185483644,201996085200,237261971636,16396531880,40690979580,33957827860,34482376068,476633862936,317563107384,(-58203149259),6781436636,1520420628,709551716,218874408712]⟩,⟨[fr400,fr8,fr64,fr72,fr226,fr3,fr5,fr13,fr405,fr7,fr10,fr227,fr11,fr218,fr223,fr215,fr416],[4,1350427464,151930212,172635316,1105109814,2049079468,277907320,689677620,3547674340,584447052,659068568,1682320516,1672689808,857880808,(-1115343261),114939604,50681062]⟩,⟨[fr400,fr8,fr64,fr72,fr20,fr5,fr289,fr221,fr251,fr227,fr11,fr218,fr401,fr402,fr223,fr220,fr85],[84,28358976744,3190534452,3625341636,46433296040,5836053720,834945858,1924118124,431219582,44283178288,28869465372,43011941858,834945858,51798280690,(-18761272997),14483230020,2413731684]⟩,⟨[fr400,fr8,fr64,fr72,fr20,fr5,fr13,fr289,fr23,fr251,fr227,fr11,fr218,fr401,fr402,fr252,fr85],[8,2700854928,303860424,345270632,3811387520,555814640,1379355240,56612485,1282745416,48703921,4874089038,2337161866,3874949123,56612485,5383657563,1817329462,229879208]⟩,⟨[fr400,fr8,fr64,fr226,fr3,fr5,fr134,fr13,fr9,fr7,fr257,fr95,fr215,fr50,fr57,fr419,fr410],[12,4051282392,455790636,16714218768,12047386248,3718845248,2885123288,2069032860,304086372,1753341156,5088991937,517905948,344818812,8689892092,8058933144,21888112864,10944056432]⟩,⟨[fr400,fr8,fr64,fr226,fr3,fr5,fr134,fr13,fr7,fr257,fr95,fr215,fr50,fr57,fr419,fr410,fr408],[2,675213732,75965106,2659000473,690190096,704275978,565322318,344838810,292223526,869282432,86317658,57469802,1110441602,1343155524,4577171614,1908477842,25340531]⟩,⟨[fr400,fr8,fr64,fr226,fr3,fr5,fr134,fr13,fr7,fr257,fr95,fr215,fr50,fr57,fr419,fr410,fr412],[12,4051282392,455790636,15954002838,2620708716,4732466488,3898744528,2069032860,1753341156,6102613177,517905948,344818812,4635407132,8058933144,29997082784,8916813952,152043186]⟩,⟨[fr400,fr8,fr64,fr226,fr3,fr5,fr134,fr13,fr7,fr257,fr95,fr215,fr50,fr57,fr419,fr410,fr416],[6,2025641196,227895318,7977001419,550138428,2619638554,2202777574,1034516430,876670578,3114657916,258952974,172409406,1304082326,4029466572,14745136082,4711812286,76021593]⟩,⟨[fr400,fr8,fr64,fr226,fr5,fr13,fr62,fr227,fr257,fr95,fr215,fr258,fr50,fr269,fr326,fr336,fr271],[4,1350427464,151930212,2339595044,277907320,689677620,8966850728,2065932024,619558801,172635316,114939604,659068568,4677529724,4814018560,506810620,101362124,1240071180]⟩,⟨[fr420,fr95,fr97,fr3,fr5,fr134,fr14,fr9,fr7,fr10,fr40,fr62,fr279,fr220,fr74,fr421,fr281],[1,37982553,43158829,429468014,182225011,112748181,172419405,25340531,146111763,736486127,1025027610,383036279,337606866,1193836539,209845103,28734901,784325943]⟩,⟨[fr420,fr95,fr97,fr3,fr5,fr134,fr14,fr9,fr7,fr221,fr40,fr279,fr220,fr74,fr284,fr424,fr281],[12,455790636,517905948,3621471052,3718845248,2885123288,2069032860,304086372,809750012,943591144,6171750856,4051282392,17390328700,2518141236,383036279,344818812,10944056432]⟩,⟨[fr420,fr97,fr3,fr5,fr134,fr14,fr9,fr7,fr221,fr40,fr279,fr220,fr74,fr288,fr15,fr424,fr281],[12,517905948,3621471052,3718845248,2885123288,2069032860,304086372,809750012,943591144,6171750856,4051282392,17390328700,2518141236,(-383036279),455790636,344818812,10944056432]⟩,⟨[fr420,fr8,fr2,fr3,fr302,fr5,fr134,fr14,fr9,fr7,fr110,fr294,fr111,fr300,fr301,fr145,fr433],[30,10128205980,6295353090,20044799190,1284821907,6727469306,4643164406,5172582150,760215930,4383352890,10073666430,(-3830362790),16001652743,21372666390,1139476590,1294764870,862047030]⟩,⟨[fr420,fr8,fr97,fr5,fr14,fr74,fr300,fr335,fr15,fr424,fr50,fr171,fr57,fr338,fr346,fr351,fr339],[4,1350427464,172635316,277907320,689677620,839380412,2849688852,112748181,151930212,114939604,5904081336,2686311048,1517416944,2885123288,584447052,101362124,7740299116]⟩]
private theorem frk13:FQ.allOk 16 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr71,fr64,fr72,fr2,fr3,fr77,fr5,fr78,fr13,fr8,fr24,fr79,fr73,fr16,fr74,fr80,fr81,fr82],[60,23931000,1557300,447420592,523873124,343539524,151805448,221955108,156072000,14808720,219301440,26521060,324374400,573922788,70730468,37026369,26011980,370060584]⟩,⟨[fr71,fr64,fr72,fr2,fr3,fr77,fr5,fr78,fr13,fr8,fr24,fr79,fr73,fr16,fr74,fr86,fr85,fr82],[60,23931000,1557300,447420592,523873124,343539524,151805448,221955108,156072000,14808720,219301440,26521060,324374400,573922788,70730468,37026369,26011980,370060584]⟩,⟨[fr71,fr64,fr72,fr3,fr21,fr22,fr13,fr89,fr24,fr40,fr90,fr73,fr74,fr87,fr91,fr92,fr93,fr85],[4,1595400,103820,101660948,7295576,4676644,10404800,987248,14620096,2342468,987248,21624960,55046172,11079892,19515520,31567292,6904575,1734132]⟩,⟨[fr71,fr1,fr2,fr3,fr5,fr83,fr13,fr8,fr24,fr40,fr16,fr74,fr99,fr14,fr95,fr100,fr97,fr101],[3,16218720,352430,35876903,1422596,4930079,7803600,740436,10965072,3978159,37148125,25555123,(-4930079),1196550,77865,15419191,1300599,15419191]⟩,⟨[fr71,fr1,fr2,fr3,fr5,fr83,fr13,fr8,fr24,fr40,fr16,fr74,fr99,fr105,fr103,fr15,fr104,fr101],[3,16218720,352430,35876903,1422596,4930079,7803600,740436,10965072,3978159,37148125,25555123,(-4930079),15419191,1196550,77865,1300599,15419191]⟩,⟨[fr71,fr1,fr2,fr3,fr5,fr83,fr13,fr8,fr24,fr40,fr16,fr74,fr99,fr109,fr103,fr107,fr108,fr101],[3,16218720,352430,35876903,1422596,4930079,7803600,740436,10965072,3978159,37148125,25555123,(-4930079),15419191,1196550,77865,1300599,15419191]⟩,⟨[fr71,fr3,fr5,fr83,fr13,fr8,fr23,fr24,fr40,fr73,fr74,fr99,fr121,fr122,fr119,fr123,fr101,fr124],[3,36229333,1422596,4930079,7803600,740436,352430,10965072,3625729,16218720,25907553,(-4930079),1196550,77865,7192533,1300599,15419191,11543578]⟩,⟨[fr71,fr2,fr3,fr5,fr83,fr13,fr8,fr9,fr10,fr110,fr99,fr111,fr122,fr119,fr123,fr127,fr128,fr129],[3,25907553,25088421,1422596,4930079,7803600,740436,10965072,6235179,16071741,(-4930079),14766641,77865,7192533,1300599,1196550,2679063,(-16218720)]⟩,⟨[fr71,fr2,fr3,fr5,fr83,fr13,fr8,fr9,fr10,fr110,fr99,fr111,fr122,fr123,fr127,fr128,fr130,fr131],[3,25907553,25088421,1422596,4930079,7803600,740436,10965072,6235179,16071741,(-4930079),14766641,77865,1300599,1196550,2679063,(-1786293),5406240]⟩,⟨[fr71,fr3,fr4,fr5,fr83,fr13,fr8,fr9,fr110,fr132,fr73,fr74,fr99,fr122,fr123,fr101,fr127,fr133],[3,50568302,10713240,1422596,4930079,7803600,740436,10965072,11141287,3625729,9026187,29533282,(-4930079),77865,1300599,2679063,1196550,7192533]⟩,⟨[fr71,fr1,fr72,fr20,fr77,fr5,fr78,fr13,fr8,fr9,fr79,fr16,fr74,fr140,fr141,fr142,fr14,fr85],[12,64874880,311460,377735968,71844170,95114004,109143936,31214400,2961744,43860288,34544404,114662592,103630212,161882286,(-106388574),39781731,4786200,5202396]⟩,⟨[fr71,fr1,fr64,fr72,fr2,fr3,fr20,fr77,fr5,fr78,fr13,fr8,fr9,fr79,fr16,fr141,fr143,fr104],[60,324374400,23931000,1557300,518151060,453142656,75470492,197338564,151805448,221955108,156072000,14808720,219301440,172722020,249548388,(-370060584),37026369,26011980]⟩,⟨[fr71,fr1,fr2,fr3,fr77,fr5,fr78,fr13,fr8,fr24,fr79,fr16,fr74,fr141,fr144,fr14,fr95,fr145],[60,324374400,447420592,523873124,343539524,151805448,221955108,156072000,14808720,219301440,26521060,249548388,70730468,(-370060584),37026369,23931000,1557300,26011980]⟩,⟨[fr71,fr1,fr64,fr3,fr77,fr5,fr13,fr8,fr24,fr79,fr16,fr148,fr141,fr149,fr15,fr97,fr150,fr151],[24,129749760,9572400,64182832,62779860,163650316,62428800,5923488,87720576,10608424,142257636,95855090,(-169243374),18347071,622920,10404792,303115514,267750280]⟩,⟨[fr71,fr1,fr64,fr2,fr3,fr5,fr83,fr13,fr8,fr23,fr40,fr16,fr154,fr152,fr15,fr97,fr155,fr156],[20,108124800,7977000,172717020,151047552,50601816,73985036,52024000,4936240,140304844,32417176,83182796,(-123353528),12342123,519100,8670660,73100480,123353528]⟩,⟨[fr71,fr1,fr72,fr2,fr3,fr22,fr13,fr89,fr90,fr74,fr157,fr154,fr158,fr112,fr159,fr14,fr85,fr160],[108,583873920,2803140,1025122892,335004348,126269388,280929600,4725552,237799156,621938164,600012876,1676615744,228348052,1836210988,(-361864677),43075800,46821564,21930144]⟩,⟨[fr71,fr1,fr72,fr77,fr22,fr13,fr24,fr79,fr141,fr112,fr167,fr14,fr85,fr168,fr169,fr170,fr171,fr50],[12,64874880,311460,38683720,14029932,31214400,43860288,5304212,44608308,187331172,(-29598957),4786200,5202396,73787520,1480872,251205252,311032680,117922660]⟩,⟨[fr71,fr1,fr72,fr2,fr3,fr22,fr13,fr24,fr154,fr112,fr159,fr14,fr85,fr42,fr180,fr181,fr50,fr182],[4,21624960,103820,128273400,49191680,4676644,10404800,17272202,39465276,111635404,(-9866319),1595400,1734132,2652106,493624,93729996,65671464,34529036]⟩,⟨[fr71,fr1,fr72,fr22,fr13,fr24,fr74,fr154,fr112,fr159,fr14,fr85,fr42,fr185,fr181,fr50,fr186,fr187],[124,670373760,3218420,144975964,322548800,535438262,751605088,2043311098,5100472608,(-847890929),49457400,53758092,82215286,1348252618,1029012182,1284210296,69505848,108407008]⟩,⟨[fr71,fr1,fr72,fr2,fr3,fr22,fr13,fr24,fr154,fr112,fr159,fr14,fr85,fr42,fr185,fr50,fr188,fr189],[12,64874880,311460,29645176,209771664,14029932,31214400,51816606,(-14824088),68466380,(-14790237),4786200,5202396,7956318,73985036,197014392,88809124,2961744]⟩,⟨[fr71,fr1,fr72,fr3,fr22,fr13,fr24,fr154,fr112,fr159,fr14,fr85,fr42,fr185,fr181,fr50,fr190,fr191],[12,64874880,311460,266005696,14029932,31214400,51816606,66602274,231319104,(-29598957),4786200,5202396,7956318,111008882,125809326,256229720,29597888,1480872]⟩,⟨[fr71,fr1,fr72,fr3,fr22,fr13,fr9,fr74,fr154,fr112,fr159,fr14,fr85,fr180,fr181,fr55,fr192,fr57],[4,21624960,103820,177465080,4676644,10404800,14620096,128273400,39465276,111635404,(-9866319),1595400,1734132,493624,93729996,(-62601936),34529036,34544404]⟩,⟨[fr71,fr1,fr72,fr3,fr77,fr22,fr13,fr24,fr141,fr112,fr167,fr14,fr85,fr42,fr201,fr202,fr50,fr203],[16,86499840,415280,334940336,14800444,18706576,41619200,69088808,(-64142292),2534824,33307275,6381600,6936528,10608424,29596888,1974496,331772664,291090204]⟩,⟨[fr71,fr1,fr72,fr2,fr20,fr22,fr13,fr24,fr74,fr207,fr141,fr112,fr167,fr14,fr85,fr42,fr208,fr209],[12,64874880,311460,196965176,25498980,14029932,31214400,51816606,222513372,123362804,310881360,226426060,(-44407677),4786200,5202396,7956318,74015772,2961744]⟩,⟨[fr71,fr1,fr64,fr72,fr3,fr77,fr22,fr13,fr9,fr210,fr79,fr74,fr207,fr141,fr211,fr112,fr212,fr85],[84,454124160,33503400,2180220,915736920,91160172,98209524,218500800,307022016,20732208,241810828,1065185644,319041952,644887064,18026068,700408212,144996075,36416772]⟩,⟨[fr71,fr1,fr64,fr72,fr3,fr77,fr22,fr13,fr9,fr210,fr79,fr74,fr207,fr141,fr211,fr112,fr85,fr213],[84,454124160,33503400,2180220,915736920,91160172,98209524,218500800,307022016,20732208,241810828,1065185644,319041952,644887064,18026068,700408212,36416772,144996075]⟩,⟨[fr71,fr64,fr72,fr2,fr3,fr5,fr83,fr13,fr8,fr9,fr10,fr90,fr74,fr157,fr154,fr214,fr129,fr215],[4,1595400,103820,34628894,36706486,5183514,9860158,10404800,987248,14620096,32062439,22202281,4028551,4114041,(-9860158),(-25096588),(-21624960),1734132]⟩,⟨[fr71,fr64,fr72,fr2,fr3,fr5,fr83,fr13,fr8,fr9,fr10,fr90,fr74,fr157,fr154,fr130,fr131,fr215],[4,1595400,103820,34628894,36706486,5183514,9860158,10404800,987248,14620096,32062439,22202281,4028551,4114041,(-9860158),(-17888268),7208320,1734132]⟩,⟨[fr71,fr64,fr72,fr2,fr3,fr77,fr5,fr78,fr13,fr8,fr24,fr79,fr207,fr141,fr211,fr216,fr133,fr215],[24,9572400,622920,213597599,214414681,104258191,31101084,59160948,62428800,5923488,87720576,10608424,6337175,(-95855090),36694142,20829768,129749760,10404792]⟩,⟨[fr278,fr8,fr2,fr3,fr20,fr77,fr5,fr134,fr14,fr9,fr7,fr79,fr220,fr292,fr15,fr100,fr97,fr293],[20,11092842060,16774156040,6439979908,2783119996,6563359932,11140341020,5103692860,5324764000,495323900,2795692980,5591398480,8179128684,2431628524,704784540,3038689603,887427340,3038689603]⟩,⟨[fr278,fr8,fr2,fr3,fr20,fr77,fr5,fr134,fr14,fr9,fr7,fr79,fr220,fr292,fr105,fr297,fr104,fr293],[20,11092842060,16774156040,6439979908,2783119996,6563359932,11140341020,5103692860,5324764000,495323900,2795692980,5591398480,8179128684,2431628524,3038689603,704784540,887427340,3038689603]⟩,⟨[fr278,fr8,fr2,fr3,fr20,fr77,fr5,fr134,fr14,fr9,fr221,fr79,fr220,fr292,fr109,fr297,fr108,fr293],[20,11092842060,16774156040,6439979908,919324676,8427155252,11140341020,5103692860,5324764000,495323900,2795692980,3727603160,8179128684,2431628524,3038689603,704784540,887427340,3038689603]⟩]
private theorem frk14:FQ.allOk 17 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr278,fr2,fr3,fr4,fr302,fr5,fr134,fr14,fr9,fr7,fr10,fr79,fr279,fr292,fr303,fr304,fr123,fr293],[24,20128987248,10411417728,3853101611,619301453,12129806318,4885828526,6389716800,594388680,3354831576,15577770240,11902268256,13311410472,2023473616,845741448,17759481216,1064912808,2975567064]⟩,⟨[fr278,fr8,fr2,fr3,fr5,fr14,fr289,fr364,fr320,fr300,fr335,fr15,fr85,fr336,fr181,fr57,fr50,fr365],[6,3327852618,23369739630,5551712321,1810994448,1597429200,102002287,6820105444,7155082146,19149280734,(-1435507333),211435362,266228202,46594883,18002516116,4566309802,9884869206,6820105444]⟩,⟨[fr278,fr8,fr2,fr3,fr5,fr14,fr366,fr300,fr335,fr15,fr85,fr336,fr181,fr57,fr203,fr50,fr367,fr337],[4,2218568412,5223698596,5809188812,1207329632,1064952800,495323900,3226077628,507514901,140956908,177485468,99064780,1373543488,4812246176,8034127948,6589912804,495323900,1224027444]⟩,⟨[fr278,fr8,fr2,fr3,fr5,fr14,fr289,fr366,fr300,fr335,fr15,fr85,fr181,fr57,fr203,fr50,fr367,fr346],[4,2218568412,6412475956,2738180632,1207329632,1064952800,99064780,99064780,3226077628,111255781,140956908,177485468,2958579968,2236561896,3279018508,6589912804,99064780,559138596]⟩,⟨[fr278,fr8,fr2,fr3,fr5,fr14,fr221,fr366,fr320,fr300,fr335,fr15,fr85,fr224,fr386,fr50,fr367,fr389],[6,3327852618,1264586120,8713783218,1810994448,1597429200,2516129316,4399959662,(-632298970),3574518502,(-765553929),211435362,266228202,1677421422,3767660692,9884869206,4399959662,148597170]⟩,⟨[fr400,fr8,fr64,fr226,fr3,fr5,fr13,fr9,fr7,fr364,fr257,fr95,fr215,fr50,fr57,fr406,fr365,fr262],[4,1350427464,151930212,5571406256,6900918704,277907320,689677620,101362124,584447052,2885123288,(-1329813463),172635316,114939604,6743461748,2686311048,2885123288,2885123288,8456557624]⟩,⟨[fr420,fr95,fr97,fr2,fr3,fr20,fr422,fr5,fr134,fr14,fr9,fr7,fr90,fr279,fr220,fr282,fr421,fr423],[20,759651060,863176580,4196902060,9134920648,4586106836,6466871352,9846094224,8456557624,3448388100,506810620,2922235260,4477185080,6752137320,14391805924,1185615607,574698020,10944056432]⟩,⟨[fr420,fr95,fr97,fr2,fr3,fr20,fr422,fr5,fr134,fr14,fr9,fr7,fr90,fr279,fr220,fr285,fr424,fr423],[20,759651060,863176580,4196902060,9134920648,4586106836,6466871352,9846094224,8456557624,3448388100,506810620,2922235260,4477185080,6752137320,14391805924,1185615607,574698020,10944056432]⟩,⟨[fr420,fr97,fr2,fr3,fr422,fr5,fr134,fr14,fr9,fr7,fr90,fr279,fr220,fr290,fr288,fr15,fr424,fr423],[8,345270632,1678760824,5029800310,2357443199,3479827006,2924012366,1379355240,202724248,1168894104,1790874032,2700854928,5298111686,1146526709,244940901,303860424,229879208,4148317231]⟩,⟨[fr420,fr95,fr97,fr3,fr21,fr5,fr14,fr7,fr425,fr40,fr90,fr279,fr74,fr287,fr91,fr290,fr291,fr424],[4,151930212,172635316,8018567808,2537531248,277907320,689677620,584447052,101362124,2382224676,101362124,1350427464,1722343700,1499261388,781601164,4101468776,811256889,114939604]⟩,⟨[fr420,fr8,fr3,fr5,fr134,fr14,fr9,fr7,fr221,fr40,fr220,fr74,fr294,fr15,fr426,fr100,fr427,fr429],[3,1012820598,905367763,929711312,721280822,517258215,76021593,202437503,235897786,1542937714,3334761577,629535309,(-383036279),113947659,129476487,1368007054,86204703,1368007054]⟩,⟨[fr420,fr8,fr3,fr5,fr134,fr14,fr9,fr7,fr221,fr40,fr220,fr74,fr294,fr105,fr297,fr45,fr430,fr429],[3,1012820598,905367763,929711312,721280822,517258215,76021593,202437503,235897786,1542937714,3334761577,629535309,(-383036279),1368007054,113947659,129476487,86204703,1368007054]⟩,⟨[fr420,fr8,fr3,fr5,fr134,fr14,fr9,fr7,fr221,fr40,fr220,fr74,fr294,fr109,fr297,fr431,fr432,fr429],[3,1012820598,905367763,929711312,721280822,517258215,76021593,202437503,235897786,1542937714,3334761577,629535309,(-383036279),1368007054,113947659,129476487,86204703,1368007054]⟩,⟨[fr420,fr3,fr5,fr134,fr14,fr9,fr7,fr221,fr40,fr279,fr74,fr294,fr303,fr437,fr304,fr438,fr429,fr439],[3,905367763,929711312,721280822,517258215,76021593,202437503,235897786,1542937714,1012820598,629535309,(-383036279),113947659,129476487,538888167,86204703,1368007054,952173502]⟩,⟨[fr420,fr2,fr3,fr302,fr5,fr134,fr14,fr9,fr7,fr110,fr294,fr111,fr437,fr304,fr438,fr308,fr440,fr310],[30,6295353090,20044799190,1284821907,6727469306,4643164406,5172582150,760215930,4383352890,10073666430,(-3830362790),16001652743,1294764870,5388881670,862047030,1139476590,3018858930,(-10128205980)]⟩,⟨[fr420,fr2,fr3,fr302,fr5,fr134,fr14,fr9,fr7,fr110,fr294,fr111,fr437,fr438,fr308,fr440,fr311,fr312],[30,6295353090,20044799190,1284821907,6727469306,4643164406,5172582150,760215930,4383352890,10073666430,(-3830362790),16001652743,1294764870,862047030,1139476590,3018858930,(-2012813010),3376068660]⟩,⟨[fr420,fr2,fr3,fr302,fr5,fr134,fr14,fr9,fr7,fr110,fr279,fr294,fr111,fr437,fr438,fr429,fr308,fr313],[6,1259070618,2801416266,15455667,1828511290,1411650310,1034516430,152043186,876670578,2014733286,947864862,(-766072558),2234295691,258952974,172409406,603771786,227895318,1077776334]⟩,⟨[fr420,fr8,fr97,fr20,fr422,fr5,fr134,fr14,fr9,fr7,fr90,fr220,fr74,fr136,fr441,fr288,fr15,fr424],[12,4051282392,517905948,15935263504,5213305082,8574021076,7740299116,2069032860,304086372,1753341156,2686311048,7250165704,2518141236,6665911354,(-7899616130),2044551635,455790636,344818812]⟩,⟨[fr420,fr8,fr95,fr97,fr2,fr3,fr20,fr422,fr5,fr134,fr14,fr9,fr7,fr90,fr220,fr441,fr321,fr430],[20,6752137320,759651060,863176580,4196902060,9134920648,4586106836,6466871352,9846094224,8456557624,3448388100,506810620,2922235260,4477185080,7639668604,(-10944056432),1185615607,574698020]⟩,⟨[fr420,fr8,fr2,fr3,fr20,fr422,fr5,fr134,fr14,fr9,fr7,fr90,fr220,fr441,fr322,fr15,fr426,fr442],[20,6752137320,4196902060,9134920648,4586106836,6466871352,9846094224,8456557624,3448388100,506810620,2922235260,4477185080,7639668604,(-10944056432),1185615607,759651060,863176580,574698020]⟩,⟨[fr420,fr8,fr95,fr3,fr20,fr5,fr14,fr9,fr221,fr90,fr220,fr443,fr441,fr146,fr45,fr427,fr150,fr151],[4,1350427464,151930212,119060832,544201772,3668836256,689677620,101362124,584447052,505805648,1552851380,1695464468,(-2201270116),239199593,172635316,114939604,2534844880,2514080164]⟩,⟨[fr420,fr8,fr95,fr2,fr3,fr5,fr134,fr14,fr9,fr221,fr90,fr74,fr441,fr300,fr146,fr45,fr427,fr153],[12,4051282392,455790636,5783916872,15679221860,4224650896,3390928936,2069032860,304086372,1753341156,1517416944,5149252556,(-1517416944),5514232668,(-130133455),517905948,344818812,8415028192]⟩,⟨[fr420,fr8,fr97,fr3,fr422,fr5,fr14,fr300,fr335,fr15,fr424,fr452,fr50,fr170,fr171,fr57,fr337,fr203],[4,1350427464,172635316,6900918704,506810620,277907320,689677620,2849688852,619558801,151930212,114939604,101362124,6743461748,1346191032,2005259600,4152832168,1240071180,8966850728]⟩,⟨[fr420,fr8,fr97,fr5,fr14,fr74,fr441,fr300,fr335,fr15,fr424,fr452,fr50,fr171,fr57,fr338,fr337,fr339],[2,675213732,86317658,138953660,344838810,673095516,253405310,1931655046,246428073,75965106,57469802,50681062,2698635358,836344904,2076416084,4230020054,620035590,4123554868]⟩,⟨[fr420,fr8,fr97,fr5,fr14,fr425,fr74,fr441,fr300,fr335,fr15,fr424,fr50,fr171,fr57,fr338,fr346,fr339],[2,675213732,86317658,138953660,344838810,50681062,470371268,50681062,1526206550,94384887,75965106,57469802,2901359606,1241793400,758708472,2000053326,292223526,2349717698]⟩,⟨[fr420,fr8,fr97,fr3,fr422,fr5,fr14,fr425,fr300,fr335,fr15,fr424,fr50,fr170,fr171,fr57,fr346,fr203],[4,1350427464,172635316,3758692860,101362124,277907320,689677620,101362124,2849688852,214110305,151930212,114939604,6743461748,940742536,3221605088,1517416944,584447052,4101468776]⟩,⟨[fr420,fr8,fr97,fr5,fr14,fr425,fr74,fr441,fr360,fr300,fr335,fr15,fr424,fr452,fr50,fr57,fr361,fr151],[72,24307694352,3107435688,5002331760,12414197160,1240071180,89301476488,4162306440,35015161316,199679657480,(-38617754557),2734743816,2068912872,584447052,32080834976,42509128344,77358216556,75044147300]⟩,⟨[fr420,fr8,fr97,fr5,fr14,fr425,fr74,fr441,fr300,fr335,fr15,fr424,fr452,fr50,fr181,fr57,fr362,fr203],[768,259282073088,33145980672,53358205440,132418103040,61585582564,584176668316,92756092004,732652443592,91214719755,29170600704,22068403968,6234101888,710567987300,330259537208,453430702336,48358156644,1574260683340]⟩,⟨[fr420,fr8,fr97,fr20,fr5,fr14,fr74,fr441,fr360,fr300,fr335,fr15,fr424,fr452,fr181,fr57,fr363,fr361],[48,16205129568,2071623792,144195347396,3334887840,8276131440,225116888372,1948156840,61585582564,284434910160,(-74167882403),1823162544,1379275248,389631368,89925001460,28339418896,826714120,251876708124]⟩,⟨[fr420,fr8,fr97,fr2,fr3,fr5,fr14,fr425,fr441,fr300,fr335,fr15,fr424,fr452,fr50,fr181,fr57,fr203],[6,2025641196,258952974,4941678320,7147860841,416860980,1034516430,103339265,346858870,4968251018,429266424,227895318,172409406,48703921,10115192622,3335748832,3542427362,8143132502]⟩,⟨[fr420,fr8,fr97,fr20,fr5,fr14,fr23,fr74,fr441,fr360,fr300,fr335,fr15,fr424,fr452,fr181,fr368,fr361],[4,1350427464,172635316,11155118408,277907320,689677620,4152832168,17898580156,506810620,4959899772,23702909180,(-5707018569),151930212,114939604,101362124,6632589580,1240071180,16339458752]⟩,⟨[fr420,fr8,fr97,fr2,fr3,fr5,fr14,fr23,fr441,fr300,fr335,fr15,fr424,fr452,fr50,fr368,fr369,fr203],[5,1688034330,215794145,2728169920,8626148380,347384150,862097025,10627282086,1678944405,6919999875,1400143530,189912765,143674505,335788881,8429327185,5313641043,209086226,22074792565]⟩]
private theorem frk15:FQ.allOk 17 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr420,fr8,fr97,fr20,fr5,fr14,fr23,fr74,fr441,fr360,fr300,fr335,fr15,fr424,fr452,fr181,fr370,fr361],[48,16205129568,2071623792,144195347396,3334887840,8276131440,28339418896,225116888372,1948156840,61585582564,284434910160,(-74167882403),1823162544,1379275248,389631368,89925001460,826714120,251876708124]⟩,⟨[fr420,fr8,fr97,fr2,fr3,fr5,fr14,fr23,fr441,fr300,fr335,fr15,fr424,fr452,fr50,fr156,fr368,fr203],[1,337606866,43158829,336547758,1725229676,69476830,172419405,1038208042,(-82383571),547655071,175485593,37982553,28734901,25340531,1685865437,209086226,310017795,2324096253]⟩,⟨[fr420,fr8,fr97,fr21,fr5,fr14,fr425,fr23,fr441,fr360,fr300,fr335,fr15,fr424,fr50,fr374,fr151,fr375],[20,6752137320,863176580,1207068960,1389536600,3448388100,506810620,7587084720,506810620,4000106652,31262492108,(-4056284445),759651060,574698020,32510239780,2922235260,16418040652,12703925984]⟩,⟨[fr420,fr8,fr97,fr2,fr3,fr5,fr14,fr425,fr23,fr441,fr300,fr335,fr15,fr424,fr50,fr374,fr203,fr151],[2,675213732,86317658,470371268,1879346430,138953660,344838810,50681062,758708472,50681062,1526206550,94384887,75965106,57469802,3371730874,292223526,2000053326,1241793400]⟩,⟨[fr420,fr8,fr97,fr5,fr14,fr221,fr441,fr300,fr335,fr15,fr424,fr224,fr453,fr454,fr170,fr171,fr50,fr361],[4,1350427464,172635316,277907320,689677620,1343155524,2892967670,8635624192,(-1207032999),151930212,114939604,758708472,2386157050,50681062,5611694512,9670541370,4357304698,366758952]⟩,⟨[fr420,fr8,fr97,fr226,fr422,fr5,fr14,fr221,fr300,fr335,fr15,fr424,fr224,fr454,fr170,fr50,fr455,fr203],[84,28358976744,3625341636,63978853420,34504593520,5836053720,14483230020,28206266004,59843465892,2367711801,3190534452,2413731684,15932877912,3450459352,81605842072,141612696708,4772314100,198605963128]⟩,⟨[fr420,fr97,fr422,fr5,fr14,fr221,fr279,fr441,fr300,fr335,fr15,fr424,fr224,fr453,fr170,fr171,fr50,fr456],[4,172635316,4015795416,277907320,689677620,1343155524,1350427464,(-565336064),368589260,(-608532641),151930212,114939604,758708472,3450459352,7740299116,5845478684,3293002396,101362124]⟩,⟨[fr420,fr8,fr97,fr2,fr3,fr5,fr14,fr221,fr441,fr300,fr335,fr15,fr424,fr224,fr457,fr454,fr181,fr50],[4,1350427464,172635316,2512070220,4772314100,277907320,689677620,1343155524,2709588194,8268865240,(-1115343261),151930212,114939604,758708472,2202777574,50681062,3875467382,6743461748]⟩,⟨[fr420,fr8,fr97,fr3,fr5,fr14,fr7,fr74,fr441,fr300,fr335,fr15,fr424,fr454,fr181,fr55,fr192,fr57],[4,1350427464,172635316,16095494616,277907320,689677620,584447052,11323180516,4912365768,12674420388,(-1115343261),151930212,114939604,50681062,10483800104,(-4579718768),4405555148,2686311048]⟩,⟨[fr420,fr8,fr97,fr226,fr3,fr5,fr14,fr221,fr441,fr300,fr335,fr15,fr424,fr224,fr465,fr50,fr203,fr466],[4,1350427464,172635316,1187862068,6799556580,277907320,689677620,1343155524,(-836344904),1176999044,575239717,151930212,114939604,758708472,50681062,7757082988,6762331912,329534284]⟩,⟨[fr420,fr8,fr97,fr3,fr422,fr5,fr14,fr221,fr220,fr441,fr335,fr15,fr424,fr224,fr467,fr50,fr203,fr456],[16,5401709856,690541264,30961196464,4533241684,1111629280,2758710480,5372622096,1025249608,(-6212002508),2423683557,607720848,459758416,3034833888,1678760824,28652607816,19431256484,405448496]⟩,⟨[fr420,fr8,fr97,fr2,fr20,fr5,fr14,fr221,fr74,fr468,fr441,fr300,fr335,fr15,fr424,fr224,fr469,fr470],[4,1350427464,172635316,3468589464,289643876,277907320,689677620,1343155524,7033105624,3935139908,10639540536,8388210292,(-1622153881),151930212,114939604,758708472,1672689808,101362124]⟩,⟨[fr420,fr8,fr95,fr97,fr2,fr5,fr14,fr7,fr425,fr221,fr90,fr74,fr468,fr441,fr395,fr300,fr396,fr424],[12,4051282392,455790636,517905948,3614506084,833721960,2069032860,298099017,304086372,1455242139,1716149622,2440390998,3232669474,8285945172,4018461156,12190279004,2433770667,344818812]⟩,⟨[fr420,fr8,fr95,fr97,fr2,fr5,fr14,fr7,fr425,fr221,fr90,fr74,fr468,fr441,fr395,fr300,fr424,fr397],[12,4051282392,455790636,517905948,3614506084,833721960,2069032860,298099017,304086372,1455242139,1716149622,2440390998,3232669474,8285945172,4018461156,12190279004,344818812,2433770667]⟩,⟨[fr420,fr95,fr97,fr2,fr3,fr20,fr5,fr134,fr14,fr9,fr221,fr90,fr443,fr441,fr395,fr398,fr310,fr471],[6,227895318,258952974,2835086590,2112952708,2688369970,3818474875,249581951,1034516430,152043186,876670578,758708472,1576015972,(-2334724444),1185615607,(-2420556806),(-2025641196),172409406]⟩,⟨[fr420,fr95,fr97,fr2,fr3,fr20,fr5,fr134,fr14,fr9,fr221,fr90,fr443,fr441,fr395,fr311,fr312,fr471],[6,227895318,258952974,2835086590,2112952708,2688369970,3818474875,249581951,1034516430,152043186,876670578,758708472,1576015972,(-2334724444),1185615607,(-1745343074),675213732,172409406]⟩,⟨[fr420,fr95,fr97,fr2,fr3,fr5,fr134,fr14,fr9,fr7,fr90,fr468,fr443,fr441,fr395,fr399,fr313,fr471],[24,911581272,1035811896,12275375174,7516782018,14572519803,1699707501,4138065720,608172744,3506682312,5372622096,1636408511,5602684191,(-6066080754),1469645406,1579662440,8102564784,689637624]⟩]
private theorem frk16:FQ.allOk 17 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr71,fr1,fr2,fr3,fr77,fr5,fr78,fr13,fr8,fr24,fr79,fr16,fr74,fr94,fr14,fr95,fr96,fr97,fr98],[30,162187200,223710296,261936562,171769762,75902724,110977554,78036000,7404360,109650720,13260530,124774194,35365234,74052738,11965500,778650,46257573,13005990,46257573]⟩,⟨[fr71,fr1,fr2,fr3,fr77,fr5,fr78,fr13,fr8,fr24,fr79,fr16,fr74,fr94,fr102,fr103,fr15,fr104,fr98],[30,162187200,223710296,261936562,171769762,75902724,110977554,78036000,7404360,109650720,13260530,124774194,35365234,74052738,46257573,11965500,778650,13005990,46257573]⟩,⟨[fr71,fr1,fr2,fr3,fr77,fr5,fr78,fr13,fr8,fr24,fr79,fr16,fr74,fr94,fr106,fr103,fr107,fr108,fr98],[30,162187200,223710296,261936562,171769762,75902724,110977554,78036000,7404360,109650720,13260530,124774194,35365234,74052738,46257573,11965500,778650,13005990,46257573]⟩,⟨[fr71,fr2,fr3,fr4,fr77,fr5,fr78,fr13,fr8,fr9,fr10,fr79,fr73,fr116,fr117,fr118,fr119,fr120,fr98],[6,51815106,51315420,10001924,13278212,7775271,14790237,15607200,1480872,21930144,1363470,17726692,32437440,5404889,2393100,155730,45389970,2601198,7751226]⟩,⟨[fr420,fr8,fr2,fr3,fr20,fr422,fr5,fr134,fr14,fr9,fr7,fr90,fr220,fr294,fr15,fr426,fr96,fr427,fr428],[5,1688034330,1049225515,2283730162,1146526709,1616717838,2461523556,2114139406,862097025,126702655,730558815,1119296270,1909917151,1185615607,189912765,215794145,684003527,143674505,684003527]⟩,⟨[fr420,fr8,fr2,fr3,fr20,fr422,fr5,fr134,fr14,fr9,fr7,fr90,fr220,fr294,fr102,fr297,fr45,fr430,fr428],[5,1688034330,1049225515,2283730162,1146526709,1616717838,2461523556,2114139406,862097025,126702655,730558815,1119296270,1909917151,1185615607,684003527,189912765,215794145,143674505,684003527]⟩,⟨[fr420,fr8,fr2,fr3,fr20,fr422,fr5,fr134,fr14,fr9,fr7,fr90,fr220,fr294,fr106,fr297,fr431,fr432,fr428],[5,1688034330,1049225515,2283730162,1146526709,1616717838,2461523556,2114139406,862097025,126702655,730558815,1119296270,1909917151,1185615607,684003527,189912765,215794145,143674505,684003527]⟩,⟨[fr420,fr2,fr3,fr20,fr422,fr5,fr134,fr14,fr9,fr7,fr90,fr279,fr292,fr426,fr434,fr435,fr304,fr436,fr428],[10,2098451030,4567460324,2293053418,3233435676,3737431505,3042663205,1724194050,253405310,1461117630,2238592540,3376068660,1185615607,18104786,379825530,413483504,7195902962,287349010,1368007054]⟩]
private theorem frk17:FQ.allOk 18 frc17=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At64x65_0:Rules53 .a 64 ⟨18650133,17480972,-16417866,4930079,8636101,8635801,0,0,5406240,50,246812,3655024,-8176213,2601200,398850,25955,433533⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.pay.pos h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos um ut erz az z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz av ezr erz hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz ut erz az z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (17) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit ut z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 vr
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ezr z0x0 z0x1 d0x0 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ut rb ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut rb ezr erz z0x0 z0x1
  ·rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos un ut uv z0x0 z0x1 z0x2 d0x0 d0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.pos un ut uv kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos un ut uv kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 11 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 12 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg ie z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 13 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 2 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk17 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk17 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk17 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 14 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk17 3 ζ h.q.he.1 h.q.hi h.q.hr h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 6 ζ h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 7 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 8 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 9 ζ h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ue cm ie hk xmu y d0x0 d1x0 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 10 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 13 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 16 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut av high.eq g0x0 wax0 wax1 wax2 d0x2 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 17 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d3x1 d4x0
        ·rcases step53 p (189) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 18 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x3 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 19 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 20 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 21 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 3 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 22 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 23 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 23 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 26 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 27 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 28 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av lm high.eq high.w2 g0x0 g0x1 y
theorem cLocalA64At64x65_1:Rules53 .a 64 ⟨1452297203,1754129611,-1647478201,510369286,850900773,-1361263040,-12191001,0,554642103,2199970842,24766195,139784649,-806519407,266238200,35239227,0,44371367⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 0 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 1 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x3 z0x4
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.pos ut erz az z0x0 z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 10 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pole.1 ut ue ezr erz z0x0 z0x1 d2x2 d2x3
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases step53 p (219) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 a (3) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 13 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut z0x0 z0x1 d0x0 d2x3 d3x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 4 h.q.hv.1 h.limit ez z0x0 d2x3 d3x0 d4x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 14 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d2x3 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 5 h.q.he.1 h.q.hv.2 z0x0 d2x3 d3x0 d4x0 d5x0 d5x1 vr
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 15 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 16 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d1x0 d2x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d2x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ezr erz z0x0 z0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.pay.floor rb ezr erz az z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor rb ezr erz az z0x0 z0x1
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.hv.1 ez kwz z0x0 d2x0
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (16) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 2 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos ut z0x0 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut ay z0x0 z0x2 d0x0 d1x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 3 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos ut z0x0 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez z0x0 z0x2 d1x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut z0x0 z0x2 d0x0 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut z0x0 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut z0x0 z0x2 d0x0 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut z0x0 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut z0x0 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.hv.1 ez kwz z0x0 d3x0
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x0 z0x2 d0x0 d2x0 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.hv.1 ez kwz z0x0 d3x0
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 25 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz uk ez z0x0 z0x2 d0x0 d1x2 d2x0 d2x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um uk z0x0 z0x2 d0x0 d3x0 d4x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x2 d0x0 d0x5 ve d1x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 9 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 26 ζ h.q.hL h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 17 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 27 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 18 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 28 ζ h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut uv cm hg ie ef gr z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 19 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 29 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 20 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 30 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 21 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 31 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 22 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 29 ζ h.q.hc h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uk ue ie g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 0 ζ h.q.he.1 h.q.hi h.q.hr h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 23 ζ h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 24 ζ h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uk ue ie g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 25 ζ h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uk ue ie y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hi h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm ie hk y d0x0 d1x0 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 27 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 29 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos un ut av hg la high.eq wax0 wax2 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (52) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 9 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d5x0
         ·rcases splitGap53 h.modT (by decide) (5) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 0 ζ h.q.hc h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 1 ζ h.q.hc h.b0 h.cz ie high.eq g0x0 wax0 wax1 wax2 d0x1 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
          ·rcases step53 p (27) with d7x0|d7x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 10 h.pay.floor high.eq high.w5 g0x0 wax0 d1x0 d5x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 2 ζ h.q.hc h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d2x0 d3x0 d4x0 d5x0 d6x0 d8x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·rcases step53 k (53) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 2 lm high.eq g0x0 wax0 d1x0 d2x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 3 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz h.pay.floor g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0 d6x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 31 ζ h.q.hc h.b0 h.cz ie g0x0 wax0 wax1 wax2 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d1x0 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d3x4
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 p (48) with d3x0|d3x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d1x0 d4x0 d5x0
         ·rcases step53 r (44) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.hv.1 ya hg ie lm d1x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 4 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d2x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 5 ζ h.q.hc h.q.hv.2 h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d3x0 d4x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 6 ζ h.q.hc h.q.hv.1 h.b0 h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d3x0 d4x0
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ay high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d5x0 d6x0
          ·rcases splitGap53 h.modT (by decide) (5) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ya g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d4x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ya g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d5x4
      ·rcases splitGap53 h.modT (by decide) (4) with d3x0|d3x0
       ·rcases step53 p (97) with d4x0|d4x0
        ·rcases step53 k (53) with d5x0|d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d1x0 d5x0 d6x0
          ·rcases step53 r (44) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.hv.1 ya hg ie lm d1x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 7 ζ h.q.hc h.q.hv.1 h.b0 h.cz um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d3x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz um uv high.eq g0x0 wax0 wax1 wax2 d0x1 d3x0 d4x0 d5x0
        ·rcases step53 k (53) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 9 ζ h.q.hc h.q.hv.1 h.b0 h.cz um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 10 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz uv high.eq g0x0 wax0 wax1 wax2 d0x1 d2x0 d2x2 d3x0 d5x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d1x0 d4x0 d5x0
         ·rcases step53 r (44) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.hv.1 ya hg ie lm d1x0 d5x0 d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 4 h.q.hv.1 ie high.w5 g0x0 wax0 d4x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 11 ζ h.q.hc h.b0 h.cz h.pay.floor uv ie high.eq high.w5 g0x0 wax0 wax1 wax2 d2x0 d3x0 d6x0 d7x0
        ·rcases step53 r (44) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 hg high.eq wax0 d2x2 d4x0 d5x0
         ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d0x1 d2x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 13 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d2x0 d3x0 d4x0 d6x0
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 5 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 14 ζ h.q.hc h.b0 h.cz ut av high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 6 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d3x1 d4x0
        ·rcases step53 p (189) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 16 ζ h.q.hc h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x3 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut ya high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 17 ζ h.q.hc h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 18 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 11 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 19 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 20 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 20 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 23 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 24 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 25 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
theorem cLocalA64At64x65_2:Rules53 .a 64 ⟨1725229676,1794706506,-1685865437,608532641,784325943,-1392851564,-112748181,0,337606866,1602696667,25340531,146111763,-712422213,172419405,37982553,43158829,28734901⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 1 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.pos um ut ez az hz.hw z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 27 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz av ez ezr erz hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ue ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases step53 p (219) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 1 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 5 h.q.he.1 h.q.hv.2 z0x0 d1x3 d2x0 d3x0 d4x0 d4x1 vr
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x0 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.pay.floor ut rb ez ezr erz az hz.hw z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (16) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 3 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ay z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 5 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 z0x2 d2x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d2x1 d3x0
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 12 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz uk ez z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d2x2 d3x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d4x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 9 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d1x0 d1x5 ve d2x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 13 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 14 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 7 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 15 ζ h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 8 ζ h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg hw z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 9 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk17 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 10 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk17 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 11 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk17 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 12 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 16 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk17 7 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hX lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 13 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 14 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 15 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 16 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur cm hk rv xmu y d0x0 d1x0 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 17 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 19 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 20 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 wax1 wax2 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d3x0
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (52) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 9 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d5x0
         ·rcases splitGap53 h.modT (by decide) (5) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·rcases step53 p (86) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 0 lm high.eq g0x0 wax0 d0x1 d2x0 d3x0 d4x0 d6x0 d7x0 d8x0
            ·rcases step53 k (53) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 2 lm high.eq g0x0 wax0 d2x0 d3x0 d7x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 22 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.b0 h.cz g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 23 ζ h.q.hc h.q.hX h.b0 h.cz ie high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d3x0 d4x0 d5x0 d6x0 d7x0
          ·rcases step53 p (27) with d7x0|d7x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 10 h.pay.floor high.eq high.w5 g0x0 wax0 d2x0 d5x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 24 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x0 d3x0 d4x0 d5x0 d6x0 d8x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·rcases step53 k (53) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 2 lm high.eq g0x0 wax0 d2x0 d3x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 25 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.b0 h.cz h.pay.floor g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0 d6x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 17 ζ h.q.hc h.q.hX h.b0 h.cz ie g0x0 wax0 wax1 wax2 d1x0 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d4x2
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 p (48) with d4x0|d4x0
        ·rcases step53 k (53) with d5x0|d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d5x0 d6x0
          ·rcases step53 r (44) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.hv.1 ya hg ie lm d2x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 26 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x0 d3x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 27 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0
        ·rcases step53 k (53) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 28 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 29 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 h.modT (by decide) (4) with d4x0|d4x0
        ·rcases step53 p (97) with d5x0|d5x0
         ·rcases step53 k (53) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 30 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d2x0 d4x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 31 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz um high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d4x0 d5x0 d6x0
         ·rcases step53 k (53) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 0 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d2x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 1 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz um high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d3x2 d4x0 d6x0
        ·rcases step53 k (53) with d5x0|d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d5x0 d6x0
          ·rcases step53 r (44) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.hv.1 ya hg ie lm d2x0 d6x0 d7x0
           ·rcases step53 e (0) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 4 h.q.hv.1 ie high.w5 g0x0 wax0 d5x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 2 ζ h.q.hc h.q.hX h.q.hv.2 h.b0 h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d4x0 d7x0 d8x0
         ·rcases step53 r (44) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 hg high.eq wax0 d3x2 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor um high.eq g0x0 wax0 wax1 wax2 d1x0 d4x0 d5x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x4
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 5 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (194) with d4x0|d4x0
        ·rcases step53 k (53) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 4 ζ h.q.hc h.q.hX h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.b0 h.cz ut g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 6 ζ h.q.hX h.q.ha h.b0 h.cz ut cm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 6 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 8 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 11 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·rcases step53 p (194) with d3x0|d3x0
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.he.2 high.eq g0x0 wax0 d0x2 d0x3 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 10 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.b0 h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 14 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 16 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
