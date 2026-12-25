import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option linter.all false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18381468 (.sub (.v 0) (.v 1))) (.mul 17570575 (.v 1))) (.mul (-16502633) (.v 2))) (.mul 4020825 (.v 3))) (.mul 9615110 (.sub (.v 4) (.v 5)))) (.mul 8266737 (.v 6))) (.mul (-1348072) (.sub (.v 7) (.v 5)))) (.mul 3097355 (.v 8))) (.mul 248080 (.v 9))) (.mul 3233328 (.v 10))) (.mul 420281 (.v 11))) (.mul 172072 (.v 12))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr5:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr8:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr16:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr17:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr18:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr19:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr20:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 13)
private noncomputable def fr21:FQ.R:=.le (.k 64) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr22:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr23:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr24:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 13)) (.v 6)) (.v 9)
private noncomputable def fr25:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 13)
private noncomputable def fr26:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr27:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 13))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr28:FQ.R:=.le (.v 13) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr30:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr31:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul 2 (.v 7)))
private noncomputable def fr32:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr33:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr34:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr35:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.v 13) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr36:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr37:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 13))
private noncomputable def fr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr39:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 13)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr40:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr41:FQ.R:=.le (.v 3) (.k 17)
private noncomputable def fr42:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def fr43:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr44:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fr45:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr46:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr47:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 13)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr49:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr50:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr51:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18381468 (.sub (.v 0) (.v 1))) (.mul 17570575 (.v 1))) (.mul (-16502633) (.v 2))) (.mul 4020825 (.v 3))) (.mul 9615110 (.sub (.v 4) (.v 5)))) (.mul 8266737 (.v 6))) (.mul (-1348072) (.sub (.v 7) (.v 5)))) (.mul 3097355 (.v 8))) (.mul 50 (.v 6))) (.mul 248080 (.v 9))) (.mul 3233328 (.v 10))) (.mul (-6843250) (.v 14))) (.mul 420281 (.v 11))) (.mul 172072 (.v 12))) (.k 0)
private noncomputable def fr52:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr53:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr54:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 8)
private noncomputable def fr55:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fr56:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr57:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 12)
private noncomputable def fr58:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr59:FQ.R:=.le (.add (.v 13) (.mul 2 (.v 14))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr60:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18381468 (.sub (.v 0) (.v 1))) (.mul 17570575 (.v 1))) (.mul (-16502633) (.v 2))) (.mul 4020825 (.v 3))) (.mul 9615110 (.sub (.v 4) (.v 5)))) (.mul 8266737 (.v 6))) (.mul (-1348072) (.sub (.v 7) (.v 5)))) (.mul 3097355 (.v 8))) (.mul 50 (.v 6))) (.mul 248080 (.v 9))) (.mul 3233328 (.v 10))) (.mul (-6843250) (.v 13))) (.mul 420281 (.v 11))) (.mul 172072 (.v 12))) (.k 0)
private noncomputable def fr61:FQ.R:=.le (.sub (.v 13) (.k 64)) (.v 8)
private noncomputable def fr62:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fr63:FQ.R:=.le (.sub (.add (.mul 2 (.v 13)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr64:FQ.R:=.le (.v 13) (.v 4)
private noncomputable def fr65:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr66:FQ.R:=.le (.mul (-15) (.k 64)) (.v 12)
private noncomputable def fr67:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr68:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def fr69:FQ.R:=.le (.mul (-10) (.k 64)) (.v 12)
private noncomputable def fr70:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 13) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fr71:FQ.R:=.le (.v 14) (.k 64)
private noncomputable def fr72:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fr73:FQ.R:=.le (.v 15) (.mul 2 (.k 64))
private noncomputable def fr74:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr75:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def fr76:FQ.R:=.le (.v 14) (.mul 2 (.k 64))
private noncomputable def fr77:FQ.R:=.le (.v 15) (.mul 3 (.k 64))
private noncomputable def fr78:FQ.R:=.le (.mul 6 (.k 64)) (.v 12)
private noncomputable def fr79:FQ.R:=.le (.v 14) (.mul 3 (.k 64))
private noncomputable def fr80:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr81:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr82:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr83:FQ.R:=.eq (.v 13) (.k 64)
private noncomputable def fr84:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr85:FQ.R:=.le (.mul 30 (.k 64)) (.v 12)
private noncomputable def fr86:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 11)
private noncomputable def fr87:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def fr88:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 5 (.v 15))) (.v 12)
private noncomputable def fr89:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 11)
private noncomputable def fr90:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr91:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 5 (.v 14))) (.v 12)
private noncomputable def fr92:FQ.R:=.le (.v 14) (.sub (.mul 4 (.v 13)) (.k 64))
private noncomputable def fr93:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def fr94:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr95:FQ.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def fr96:FQ.R:=.le (.mul 4 (.v 13)) (.v 14)
private noncomputable def fr97:FQ.R:=.eq (.v 8) (.v 13)
private noncomputable def fr98:FQ.R:=.eq (.v 13) (.mul 3 (.k 64))
private noncomputable def fr99:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 8))
private noncomputable def fr100:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr101:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr102:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr103:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr104:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr105:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr106:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr107:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 13)) (.v 0))
private noncomputable def fr108:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr109:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 13)) (.v 4))
private noncomputable def fr110:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr111:FQ.R:=.le (.mul 0 (.k 64)) (.v 12)
private noncomputable def fr112:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr113:FQ.R:=.le (.mul (-13) (.k 64)) (.v 12)
private noncomputable def fr114:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def fr115:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def fr116:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def fr117:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def fr118:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr119:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def fr120:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr121:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def fr122:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr123:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr124:FQ.R:=.le (.mul (-3) (.k 64)) (.v 12)
private noncomputable def fr125:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr126:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr127:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr128:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def fr129:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr130:FQ.R:=.eq (.v 14) (.k 64)
private noncomputable def fr131:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr132:FQ.R:=.le (.mul (-12) (.k 64)) (.v 12)
private noncomputable def fr133:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr134:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr135:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr136:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr137:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr138:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr139:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13))
private noncomputable def fr140:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)))) (.mul 2 (.v 9))
private noncomputable def fr141:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr142:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr143:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 15)))
private noncomputable def fr144:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr145:FQ.R:=.le (.sub (.v 13) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 13))
private noncomputable def fr147:FQ.R:=.le (.v 9) (.k 184)
private noncomputable def fr148:FQ.R:=.le (.add (.k 184) (.k 1)) (.v 9)
private noncomputable def fr149:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr150:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr151:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr152:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr153:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def fr154:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr155:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr156:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr157:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr158:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr159:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr160:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr161:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr162:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr163:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr164:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr165:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.k 0)
private noncomputable def fr166:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr167:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr168:FQ.R:=.le (.mul (-9) (.k 64)) (.v 12)
private noncomputable def fr169:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr170:FQ.R:=.eq (.v 14) (.mul 2 (.k 64))
private noncomputable def fr171:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr172:FQ.R:=.le (.mul (-6) (.k 64)) (.v 12)
private noncomputable def fr173:FQ.R:=.eq (.v 14) (.mul 3 (.k 64))
private noncomputable def fr174:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr175:FQ.R:=.le (.mul 4 (.k 64)) (.v 14)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr93,fr94],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr160,fr3,fr161,fr162,fr163,fr164],[2,1,1,1,(-3),1]⟩]
private theorem frk1:FQ.allOk 6 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr52,fr133,fr29,fr134,fr135,fr136,fr137,fr138],[3,3,5,6,1,(-1),1,9]⟩]
private theorem frk2:FQ.allOk 7 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr15,fr16,fr2,fr52,fr101,fr102,fr103,fr104,fr105],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr15,fr16,fr2,fr52,fr101,fr102,fr103,fr104,fr106],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr15,fr16,fr2,fr52,fr101,fr102,fr104,fr121,fr122],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr149,fr150,fr151,fr152,fr153,fr154,fr155,fr156],[14,4,12,8,(-3),6,6,12]⟩]
private theorem frk3:FQ.allOk 8 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[6,18584130,71899337,73210068,27303313,4865358,1488480,19399968,5004398,22298915,27208984,8088432,2521686,1032432]⟩,⟨[fr0,fr1,fr14,fr2,fr3,fr5,fr6,fr7,fr18,fr30,fr10,fr48,fr49,fr50],[2,6194710,840562,16533474,7869280,1621786,496160,3964457,2502199,11529678,10737794,16534076,1021971,344144]⟩]
private theorem frk4:FQ.allOk 13 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr1,fr14,fr2,fr15,fr16,fr5,fr6,fr17,fr18,fr19,fr20,fr21,fr22,fr23],[4,12389420,1681124,236417372,969780720,662158556,3243572,992320,7201528,12933312,186816348,16534076,30894385,688288,16534076]⟩,⟨[fr0,fr1,fr14,fr2,fr15,fr16,fr4,fr5,fr24,fr25,fr9,fr19,fr21,fr22,fr26],[12,37168260,5043372,335842508,281886092,18233528,31382068,9730716,821408,11599168,21425716,203616780,16677035,2064864,2155552]⟩,⟨[fr0,fr1,fr14,fr2,fr15,fr16,fr4,fr5,fr25,fr9,fr19,fr21,fr22,fr27,fr26],[36,111504780,15130116,1014098788,885085860,74414376,69503964,29192148,44654400,49491804,630564132,53316737,6194592,821408,6466656]⟩,⟨[fr0,fr1,fr14,fr2,fr3,fr5,fr28,fr7,fr29,fr30,fr9,fr21,fr22,fr27,fr31],[6,18584130,2521686,86798650,4739988,4865358,54540582,19399968,49413570,29580942,34717428,17196695,1032432,496160,61982982]⟩,⟨[fr0,fr1,fr14,fr2,fr3,fr4,fr5,fr28,fr18,fr19,fr32,fr21,fr22,fr33,fr34],[4,12389420,1681124,73514614,13083192,13221752,3243572,4961600,16534076,37966866,13278322,2787833,688288,3600764,496160]⟩,⟨[fr0,fr1,fr14,fr2,fr3,fr4,fr5,fr28,fr7,fr29,fr9,fr19,fr21,fr22,fr35],[4,12389420,1681124,68553014,23006392,11615274,3243572,14884800,12933312,9837604,21452878,11552388,2787833,688288,496160]⟩,⟨[fr0,fr1,fr14,fr2,fr15,fr36,fr5,fr18,fr19,fr20,fr21,fr22,fr33,fr37,fr38],[4,12389420,1681124,81069092,25032156,11122074,3243572,16534076,45521344,1961118,2787833,688288,3600764,900804,496160]⟩,⟨[fr0,fr1,fr14,fr2,fr3,fr4,fr5,fr28,fr18,fr21,fr22,fr33,fr39,fr40,fr41],[1,3097355,420281,8886937,2437695,5786238,810893,9923200,4133519,1215334,172072,900191,124040,16502633,2073503]⟩,⟨[fr0,fr1,fr14,fr2,fr3,fr4,fr5,fr28,fr18,fr22,fr27,fr33,fr39,fr40,fr42],[85,263275175,35723885,749312975,462424215,491830230,68925905,515331820,351349115,14626120,2430668,76516235,6897398,1402723805,188352445]⟩,⟨[fr0,fr1,fr14,fr2,fr3,fr5,fr7,fr21,fr22,fr27,fr39,fr43,fr44,fr45,fr46],[300,929206500,126084300,2655713585,3583858320,243267900,969998400,188352445,51621600,4147006,30991491,4950789900,2417114190,2480111400,6570099780]⟩,⟨[fr0,fr1,fr14,fr2,fr3,fr5,fr28,fr7,fr29,fr30,fr9,fr19,fr21,fr22,fr47],[4,12389420,1681124,60321888,13083192,3243572,34731200,12933312,29684004,16462252,23144952,1629188,2787833,688288,496160]⟩,⟨[fr60,fr14,fr3,fr52,fr53,fr6,fr17,fr18,fr30,fr61,fr62,fr56,fr49,fr57,fr63],[12,5043372,134672252,11744872,21475588,2976960,8676784,38799936,12927800,37168260,196409348,99201444,36301837,2064864,120680044]⟩,⟨[fr60,fr14,fr3,fr52,fr53,fr6,fr17,fr18,fr30,fr61,fr62,fr56,fr64,fr65,fr66],[12,5043372,255352296,11744872,21475588,2976960,8676784,38799936,12927800,37168260,75729304,99201444,120680044,1324681,2064864]⟩,⟨[fr60,fr1,fr3,fr4,fr80,fr5,fr6,fr7,fr81,fr82,fr56,fr67,fr83,fr84,fr85],[6,18584130,122717214,5462473,5368897,4865358,1488480,19399968,93576,49415076,99015798,(-2649362),41059500,2521686,1032432]⟩,⟨[fr60,fr1,fr14,fr15,fr52,fr53,fr6,fr7,fr56,fr83,fr112,fr113,fr115,fr45,fr116],[12,37168260,5043372,327541928,96862304,106593020,2976960,38799936,99201444,82119000,(-22604039),2064864,205797476,99204456,255352296]⟩,⟨[fr60,fr1,fr14,fr2,fr3,fr5,fr6,fr7,fr83,fr112,fr113,fr115,fr45,fr40,fr117],[1,3097355,420281,8266787,17570575,810893,248080,3233328,6843250,337018,172072,8267038,8267038,16502633,5368897]⟩,⟨[fr60,fr1,fr14,fr2,fr3,fr52,fr53,fr6,fr7,fr56,fr83,fr123,fr124,fr127,fr45],[12,37168260,5043372,107752244,268280096,11744872,21475588,2976960,38799936,112129244,82119000,(-1324681),2064864,120680044,99204456]⟩]
private theorem frk5:FQ.allOk 14 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr51,fr14,fr2,fr3,fr36,fr52,fr53,fr6,fr7,fr25,fr54,fr55,fr56,fr57,fr58,fr59],[3,1260843,24265636,19017701,6155873,7743855,10176534,744240,9699984,8267038,9292065,29871789,534725,516216,6131826,14422911]⟩,⟨[fr51,fr14,fr2,fr3,fr15,fr36,fr52,fr53,fr6,fr7,fr25,fr54,fr55,fr49,fr57,fr59],[30,12608430,248003610,209357064,43707358,98349686,89702202,114028992,7442400,96999840,82670380,92920650,249663282,15329565,5162160,181020066]⟩,⟨[fr60,fr1,fr2,fr3,fr52,fr53,fr6,fr18,fr30,fr62,fr56,fr67,fr12,fr71,fr69,fr72],[6,18584130,4338392,62997734,5872436,10737794,1488480,19399968,10802292,79620544,45262330,(-2649362),2521686,30170011,1032432,30170011]⟩,⟨[fr60,fr1,fr2,fr3,fr52,fr53,fr6,fr18,fr30,fr62,fr56,fr67,fr76,fr74,fr75,fr72],[6,18584130,4338392,62997734,5872436,10737794,1488480,19399968,10802292,79620544,45262330,(-2649362),30170011,2521686,1032432,30170011]⟩,⟨[fr60,fr1,fr2,fr3,fr52,fr53,fr6,fr18,fr30,fr62,fr56,fr67,fr79,fr74,fr78,fr72],[6,18584130,4338392,62997734,5872436,10737794,1488480,19399968,10802292,79620544,45262330,(-2649362),30170011,2521686,1032432,30170011]⟩,⟨[fr60,fr52,fr5,fr53,fr6,fr17,fr18,fr30,fr61,fr56,fr67,fr89,fr90,fr91,fr72,fr92],[6,73208562,67336126,10737794,1488480,4338392,19399968,6463900,18584130,49600722,(-2649362),2521686,8260014,1032432,30170011,22486165]⟩,⟨[fr60,fr3,fr4,fr80,fr5,fr6,fr7,fr81,fr82,fr56,fr67,fr90,fr91,fr95,fr96,fr97],[6,122717214,5462473,5368897,4865358,1488480,19399968,93576,49415076,99015798,(-2649362),8260014,1032432,2521686,5162160,(-18584130)]⟩,⟨[fr60,fr3,fr4,fr80,fr5,fr6,fr7,fr81,fr82,fr56,fr67,fr91,fr95,fr96,fr98,fr99],[6,122717214,5462473,5368897,4865358,1488480,19399968,93576,49415076,99015798,(-2649362),1032432,2521686,5162160,(-2065304),6194710]⟩,⟨[fr60,fr3,fr80,fr5,fr53,fr6,fr7,fr18,fr82,fr61,fr56,fr67,fr91,fr72,fr95,fr100],[27,510957386,21775901,17125840,4768271,6698160,77342222,9957634,203294758,46458522,426498007,(-11922129),4645944,23229720,11347587,37170063]⟩,⟨[fr51,fr1,fr15,fr52,fr53,fr6,fr18,fr25,fr55,fr56,fr107,fr108,fr109,fr110,fr12,fr111],[12,37168260,430440666,192559514,10895810,2976960,38799936,7201528,123678476,194898654,95697210,152453558,(-102898738),41234035,5043372,2064864]⟩,⟨[fr51,fr1,fr14,fr15,fr52,fr6,fr7,fr29,fr25,fr55,fr56,fr107,fr109,fr112,fr113,fr114],[12,37168260,5043372,582894224,203455324,2976960,38799936,347073372,148759276,428585592,205794464,106593020,(-255352296),41234035,2064864,304907116]⟩,⟨[fr51,fr1,fr14,fr3,fr52,fr53,fr6,fr7,fr55,fr56,fr109,fr112,fr113,fr45,fr43,fr44],[20,61947100,8405620,304907116,59801468,76019328,4961600,64666560,104495088,165335740,(-120680044),17905539,3441440,165340760,(-139360392),(-120680044)]⟩,⟨[fr51,fr1,fr14,fr2,fr3,fr52,fr53,fr6,fr17,fr30,fr55,fr109,fr112,fr113,fr118,fr119],[20,61947100,8405620,165335740,139571376,59801468,76019328,4961600,139365412,25975348,104495088,(-120680044),17905539,3441440,64666560,120680044]⟩,⟨[fr51,fr1,fr2,fr3,fr15,fr52,fr6,fr7,fr18,fr25,fr55,fr107,fr109,fr120,fr12,fr75],[20,61947100,241355068,63552048,18685368,135820796,4961600,48987254,15679306,44660716,104495088,76019328,(-120680044),17905539,8405620,3441440]⟩,⟨[fr51,fr1,fr14,fr3,fr36,fr52,fr6,fr18,fr25,fr55,fr107,fr109,fr123,fr124,fr125,fr126],[24,74336520,10086744,59495096,47573484,171368636,5953920,77599872,14403056,150545148,95415034,(-157391574),23582567,4129728,293817922,272858720]⟩,⟨[fr51,fr1,fr14,fr2,fr3,fr52,fr53,fr6,fr17,fr30,fr55,fr109,fr123,fr124,fr118,fr119],[20,61947100,8405620,165335740,139571376,59801468,76019328,4961600,139365412,25975348,104495088,(-120680044),17905539,3441440,64666560,120680044]⟩,⟨[fr51,fr1,fr2,fr3,fr5,fr24,fr25,fr56,fr128,fr109,fr129,fr130,fr131,fr12,fr132,fr26],[36,111504780,300498364,128011884,29192148,2464224,77648936,225563900,193660428,538129852,72720488,547974992,(-105782433),15130116,6194592,6466656]⟩,⟨[fr51,fr1,fr5,fr7,fr29,fr25,fr109,fr129,fr130,fr131,fr12,fr132,fr139,fr140,fr141,fr142],[28,86725940,22705004,90533184,43269968,91582344,87995836,56411100,367602672,(-62876975),11767868,4818016,144846980,3473120,521163996,588449852]⟩,⟨[fr51,fr1,fr5,fr18,fr56,fr109,fr130,fr131,fr12,fr132,fr33,fr146,fr140,fr144,fr40,fr147],[124,384072020,100550732,512556356,686018300,2038091614,4924746228,(-806733575),52114844,21336928,111623684,1356003614,68208800,1016940326,1360308192,105655680]⟩,⟨[fr51,fr1,fr2,fr3,fr5,fr18,fr109,fr130,fr131,fr12,fr132,fr33,fr146,fr144,fr40,fr148],[4,12389420,66135300,70282300,3243572,16534076,10737794,48848588,(-4020825),1681124,688288,3600764,10737794,43805946,66010532,992320]⟩,⟨[fr51,fr1,fr3,fr5,fr7,fr56,fr109,fr130,fr131,fr12,fr132,fr140,fr144,fr43,fr44,fr45],[4,12389420,178376456,3243572,12933312,128932876,41321988,110016976,(-8982425),1681124,688288,496160,95865728,(-62922344),36360388,33068152]⟩,⟨[fr51,fr1,fr3,fr36,fr5,fr18,fr55,fr109,fr131,fr12,fr132,fr33,fr157,fr158,fr40,fr159],[16,49557680,330042912,13222756,12974288,66136304,9529304,(-59510652),36803525,6724496,2753152,14403056,26441496,1984640,330176424,290932900]⟩,⟨[fr51,fr1,fr2,fr15,fr5,fr18,fr56,fr128,fr109,fr130,fr131,fr12,fr132,fr33,fr165,fr166],[12,37168260,191359256,20666940,9730716,49602228,218698536,122343092,312479220,217705072,(-41832075),5043372,2064864,10802292,69434856,2976960]⟩,⟨[fr51,fr1,fr14,fr2,fr5,fr7,fr24,fr18,fr25,fr56,fr128,fr109,fr129,fr130,fr167,fr168],[12,37168260,5043372,124873816,9730716,27593391,2976960,11206545,25597122,4209306,26904718,58093992,42056292,90688112,18016395,2064864]⟩,⟨[fr51,fr1,fr14,fr2,fr5,fr7,fr24,fr18,fr25,fr56,fr128,fr109,fr129,fr130,fr66,fr169],[12,37168260,5043372,124873816,9730716,27593391,2976960,11206545,25597122,4209306,26904718,58093992,42056292,90688112,2064864,18016395]⟩,⟨[fr51,fr14,fr2,fr3,fr52,fr53,fr6,fr7,fr25,fr128,fr107,fr109,fr129,fr170,fr171,fr172],[24,10086744,257175246,166011018,68865659,8172709,5953920,77599872,66136304,18695167,40077191,(-50127994),34231822,(-85135176),(-74336520),4129728]⟩,⟨[fr51,fr14,fr2,fr3,fr52,fr53,fr6,fr7,fr25,fr128,fr107,fr109,fr129,fr173,fr174,fr172],[24,10086744,257175246,166011018,68865659,8172709,5953920,77599872,66136304,18695167,40077191,(-50127994),34231822,(-60356336),24778840,4129728]⟩,⟨[fr51,fr14,fr2,fr3,fr36,fr52,fr6,fr7,fr25,fr56,fr128,fr107,fr109,fr175,fr100,fr172],[12,5043372,72768289,138824843,4471601,38519184,2976960,38799936,33068152,68463644,17905539,24124950,(-7948086),5399328,37168260,2064864]⟩]
private theorem frk6:FQ.allOk 15 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr51,fr1,fr2,fr3,fr36,fr52,fr53,fr6,fr29,fr18,fr25,fr55,fr67,fr12,fr68,fr69,fr70],[20,61947100,165335740,139571376,94704696,59801468,76019328,4961600,41918404,64666560,25975348,104495088,71622156,8405620,30170011,3441440,30170011]⟩,⟨[fr51,fr1,fr2,fr3,fr36,fr52,fr53,fr6,fr29,fr18,fr25,fr55,fr67,fr73,fr74,fr75,fr70],[20,61947100,165335740,139571376,94704696,59801468,76019328,4961600,41918404,64666560,25975348,104495088,71622156,30170011,8405620,3441440,30170011]⟩,⟨[fr51,fr1,fr2,fr3,fr36,fr52,fr53,fr6,fr29,fr18,fr25,fr55,fr67,fr77,fr74,fr78,fr70],[20,61947100,165335740,139571376,94704696,59801468,76019328,4961600,41918404,64666560,25975348,104495088,71622156,30170011,8405620,3441440,30170011]⟩,⟨[fr51,fr2,fr3,fr36,fr52,fr53,fr6,fr7,fr25,fr81,fr54,fr56,fr67,fr86,fr87,fr88,fr70],[9,67461650,64277923,30416344,24176346,31474383,2232720,29099952,15686732,13671573,27876195,6939433,26761341,3782529,58493097,1548648,11525769]⟩,⟨[fr51,fr1,fr2,fr3,fr5,fr18,fr143,fr109,fr130,fr131,fr12,fr132,fr33,fr140,fr144,fr40,fr145],[4,12389420,128932876,49443580,3243572,16534076,36360388,41321988,110016976,(-8982425),1681124,688288,3600764,496160,95865728,66010532,36360388]⟩]
private theorem frk7:FQ.allOk 16 frc7=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointF64_1_63:Rules53 .f 64 ⟨18381468,17570575,-16502633,4020825,9615110,8266737,-1348072,0,3097355,50,248080,3233328,-6843250,0,420281,0,172072⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk4 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.pay.pos h.pay.pole.1 uk ezr kz t0 l0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.pay.pos um ut erz az t0 y0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.pay.floor av ezr erz t0 y0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi av ezr erz t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.limit h.pay.pole.1 un uv ezr t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.limit ut erz hz.hw t0 y0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.limit h.pay.pole.1 un ezr erz t0 y0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi ut erz az t0 y0 d1x0 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (17) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.limit ut t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.limit ut y0 d0x0 d1x0 d1x3 d2x0 d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.pay.pole.1 t0 y0 d0x0 d1x3 d2x0 d2x1 d2x5 vr
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.limit h.pay.pole.1 un uv ezr erz t0 y0 d1x3
  ·have tf:4*(k-r+w)≤ -64:=by omega
   exact Int.not_lt.mp fun ζ=>FQ.f13 frk4 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 ut uv kz kwz tf y0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg ie z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 11 ζ h.q.hL h.q.hi h.b0 h.so h.pay.pos um ut uv cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 11 ζ h.q.hL h.q.hi h.b0 h.so h.pay.pos um ut uv cm hg ie z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 12 ζ h.q.hL h.q.hi h.b0 h.so h.pay.pos um ut uv cm hg ie gr z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 13 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.pay.pos h.pay.pole.1 ur ue ie hk g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 3 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av ur cm ie hk lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 5 ζ h.b0 h.bi h.so h.pay.pos um ut uv cm ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 6 ζ h.q.hi h.q.hr h.q.hs h.bi h.pay.pos h.pay.pole.1 ur ue ie hk g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 7 ζ h.q.hi h.q.hr h.q.hs h.bi h.pay.pos h.pay.pole.1 ur ue ie hk y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 8 ζ h.q.hi h.q.hs h.bi h.so h.pay.pos h.pay.pole.1 ut ue cm ie hk y d0x0 d1x0 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 9 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (57) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 10 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (35) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 14 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 11 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um uv hg high.eq wax0 wax1 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 13 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 14 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.pay.pos ut av hg la high.eq wax0 wax2 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um uv hg high.eq wax0 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk2 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 17 ζ h.q.hc h.bi h.pay.pole.1 un av high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d0x3 d1x0 d2x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi ut ay high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·rcases step53 p (184) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 18 ζ h.q.hc h.bi ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 19 ζ h.q.hc h.q.he.1 h.q.hi h.bi ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 20 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 3 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 21 ζ h.q.hc h.q.hi h.q.ha h.bi ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk1 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 22 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 22 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 23 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 24 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 25 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 26 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 27 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.pay.pos h.pay.pole.1 av ie lm la high.eq g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
