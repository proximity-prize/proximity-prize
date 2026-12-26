import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1954261800 (.sub (.v 0) (.v 1))) (.mul 1954261800 (.v 1))) (.mul (-1835678000) (.v 2))) (.mul 510480600 (.v 3))) (.mul 1006183000 (.sub (.v 4) (.v 5)))) (.mul (-1516659600) (.v 6))) (.mul (-349069700) (.sub (.v 7) (.v 5)))) (.mul 24184400 (.v 8))) (.mul 27595100 (.v 9))) (.mul 170567800 (.v 10))) (.mul 45380500 (.v 11))) (.mul 21312700 (.v 12))) (.mul 29088900 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr4:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr5:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr6:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr7:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr8:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr10:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr15:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def fr16:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr18:FQ.R:=.le (.mul (-2) (.v 14)) (.v 12)
private noncomputable def fr19:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr20:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr21:FQ.R:=.le (.neg (.v 14)) (.v 11)
private noncomputable def fr22:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr23:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr24:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr25:FQ.R:=.eq (.v 14) (.k 32)
private noncomputable def fr26:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr27:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr28:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr29:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr30:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr31:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr32:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr33:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr35:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr36:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr37:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr39:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr40:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr41:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr42:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr43:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr44:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr45:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr46:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr47:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr48:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr49:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr50:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr51:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr52:FQ.R:=.le (.v 15) (.k 2)
private noncomputable def fr53:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr54:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr55:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def fr56:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 5)
private noncomputable def fr57:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr58:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 8)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr59:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.v 7)
private noncomputable def fr60:FQ.R:=.le (.add (.add (.v 5) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr61:FQ.R:=.le (.add (.v 5) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 6)) (.v 0))
private noncomputable def fr62:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 1))) (.add (.sub (.v 3) (.v 5)) (.v 0))
private noncomputable def fr63:FQ.R:=.le (.v 6) (.k 88)
private noncomputable def fr64:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 0))
private noncomputable def fr65:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def fr66:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.v 7)
private noncomputable def fr67:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 40 (.v 3))) (.mul 10 (.v 8))) (.k 2)) (.mul 3 (.add (.add (.v 6) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr68:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr69:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr70:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr71:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 15)
private noncomputable def fr72:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 9)
private noncomputable def fr73:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr74:FQ.R:=.le (.v 9) (.k 88)
private noncomputable def fr75:FQ.R:=.le (.mul (-8) (.v 14)) (.v 13)
private noncomputable def fr76:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr77:FQ.R:=.le (.mul (-12) (.v 14)) (.v 13)
private noncomputable def fr78:FQ.R:=.le (.mul 3 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr79:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr80:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr81:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr82:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def fr83:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1954261800 (.sub (.v 0) (.v 1))) (.mul 1954261800 (.v 1))) (.mul (-1835678000) (.v 2))) (.mul 510480600 (.v 3))) (.mul 1006183000 (.sub (.v 4) (.v 5)))) (.mul (-1516659600) (.v 6))) (.mul (-349069700) (.sub (.v 7) (.v 5)))) (.mul 24184400 (.v 8))) (.mul 27595100 (.v 9))) (.mul 170567800 (.v 10))) (.mul (-507260150) (.v 15))) (.mul 45380500 (.v 11))) (.mul 21312700 (.v 12))) (.mul 29088900 (.v 13))) (.k 0)
private noncomputable def fr84:FQ.R:=.le (.add (.mul (-12) (.v 14)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr85:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr86:FQ.R:=.le (.v 14) (.v 15)
private noncomputable def fr87:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1954261800 (.sub (.v 0) (.v 1))) (.mul 1954261800 (.v 1))) (.mul (-1835678000) (.v 2))) (.mul 510480600 (.v 3))) (.mul 1006183000 (.sub (.v 4) (.v 5)))) (.mul (-1516659600) (.v 6))) (.mul (-349069700) (.sub (.v 7) (.v 5)))) (.mul 24184400 (.v 8))) (.mul 27595100 (.v 9))) (.mul 170567800 (.v 10))) (.mul (-507260150) (.v 16))) (.mul 45380500 (.v 11))) (.mul 21312700 (.v 12))) (.mul 29088900 (.v 13))) (.k 0)
private noncomputable def fr88:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr89:FQ.R:=.le (.v 14) (.v 16)
private noncomputable def fr90:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr91:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr92:FQ.R:=.le (.mul 2 (.v 14)) (.v 16)
private noncomputable def fr93:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def fr94:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr95:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr96:FQ.R:=.le (.sub (.v 16) (.v 14)) (.v 8)
private noncomputable def fr97:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr98:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.v 14))) (.v 13)
private noncomputable def fr99:FQ.R:=.le (.mul 2 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr100:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def fr101:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 8)
private noncomputable def fr102:FQ.R:=.le (.mul 5 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr103:FQ.R:=.le (.mul 7 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr104:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr105:FQ.R:=.le (.mul (-5) (.v 14)) (.v 13)
private noncomputable def fr106:FQ.R:=.le (.sub (.v 17) (.v 14)) (.v 11)
private noncomputable def fr107:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr108:FQ.R:=.le (.v 17) (.v 14)
private noncomputable def fr109:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr110:FQ.R:=.le (.v 16) (.v 14)
private noncomputable def fr111:FQ.R:=.le (.sub (.v 16) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr112:FQ.R:=.le (.sub (.v 16) (.v 14)) (.v 11)
private noncomputable def fr113:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr114:FQ.R:=.le (.v 17) (.mul 2 (.v 14))
private noncomputable def fr115:FQ.R:=.le (.mul 2 (.v 14)) (.v 13)
private noncomputable def fr116:FQ.R:=.le (.mul 2 (.v 14)) (.v 11)
private noncomputable def fr117:FQ.R:=.le (.v 16) (.mul 2 (.v 14))
private noncomputable def fr118:FQ.R:=.le (.mul 9 (.v 14)) (.v 13)
private noncomputable def fr119:FQ.R:=.le (.v 17) (.mul 3 (.v 14))
private noncomputable def fr120:FQ.R:=.le (.v 16) (.mul 3 (.v 14))
private noncomputable def fr121:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr122:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 15)) (.v 14))
private noncomputable def fr123:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr124:FQ.R:=.eq (.v 15) (.v 14)
private noncomputable def fr125:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr126:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr127:FQ.R:=.le (.mul 4 (.v 15)) (.v 11)
private noncomputable def fr128:FQ.R:=.le (.mul 3 (.v 14)) (.v 12)
private noncomputable def fr129:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr130:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr131:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 0))
private noncomputable def fr132:FQ.R:=.le (.mul 3 (.v 4)) (.sub (.add (.mul 2 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 1)))
private noncomputable def fr133:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr134:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr135:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr136:FQ.R:=.le (.k 1) (.add (.v 3) (.v 0))
private noncomputable def fr137:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr138:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr139:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr140:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr141:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr142:FQ.R:=.le (.add (.mul (-3) (.v 14)) (.mul 3 (.v 17))) (.v 13)
private noncomputable def fr143:FQ.R:=.le (.mul 2 (.v 14)) (.v 15)
private noncomputable def fr144:FQ.R:=.le (.add (.mul (-3) (.v 14)) (.mul 3 (.v 16))) (.v 13)
private noncomputable def fr145:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr146:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.v 6))
private noncomputable def fr147:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr148:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr149:FQ.R:=.eq (.v 6) (.k 32)
private noncomputable def fr150:FQ.R:=.le (.v 6) (.v 8)
private noncomputable def fr151:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr152:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.v 6))
private noncomputable def fr153:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr154:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def fr155:FQ.R:=.le (.mul (-9) (.v 14)) (.v 13)
private noncomputable def fr156:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr157:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def fr158:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 14))
private noncomputable def fr159:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 8)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr160:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.v 7))
private noncomputable def fr161:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 8)) (.v 4))
private noncomputable def fr162:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def fr163:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr164:FQ.R:=.le (.v 7) (.v 9)
private noncomputable def fr165:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 8)) (.k 0)
private noncomputable def fr166:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def fr167:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 14))
private noncomputable def fr168:FQ.R:=.le (.mul 0 (.v 14)) (.v 13)
private noncomputable def fr169:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 14))
private noncomputable def fr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.v 7))
private noncomputable def fr171:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def fr172:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr173:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr174:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr175:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr176:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 14))
private noncomputable def fr178:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr179:FQ.R:=.eq (.v 16) (.v 14)
private noncomputable def fr180:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr181:FQ.R:=.le (.v 9) (.k 53)
private noncomputable def fr182:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr183:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr184:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def fr185:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr186:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr187:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr188:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr189:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr190:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr191:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 10))
private noncomputable def fr192:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def fr193:FQ.R:=.le (.v 4) (.v 6)
private noncomputable def fr194:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr195:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr196:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr197:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr198:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr199:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr200:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr201:FQ.R:=.le (.mul 8 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr202:FQ.R:=.eq (.v 16) (.mul 2 (.v 14))
private noncomputable def fr203:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr204:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 14))
private noncomputable def fr205:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 14))
private noncomputable def fr206:FQ.R:=.le (.mul 11 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr207:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 20))
private noncomputable def fr208:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr209:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 1))
private noncomputable def fr210:FQ.R:=.le (.mul 4 (.add (.k 1) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr211:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr212:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr213:FQ.R:=.le (.v 9) (.k 34)
private noncomputable def fr214:FQ.R:=.le (.add (.k 34) (.k 1)) (.v 9)
private noncomputable def fr215:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr216:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr217:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def fr218:FQ.R:=.le (.mul 11 (.v 7)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr219:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def fr220:FQ.R:=.le (.v 6) (.k 34)
private noncomputable def fr221:FQ.R:=.eq (.v 9) (.mul 2 (.v 7))
private noncomputable def fr222:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 9)) (.v 8)) (.v 3))
private noncomputable def fr223:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr224:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr225:FQ.R:=.eq (.v 6) (.mul 2 (.v 4))
private noncomputable def fr226:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fr227:FQ.R:=.eq (.v 15) (.mul 2 (.v 14))
private noncomputable def fr228:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr229:FQ.R:=.eq (.v 16) (.mul 3 (.v 14))
private noncomputable def fr230:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 14))
private noncomputable def fr231:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr232:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.v 14))
private noncomputable def fr233:FQ.R:=.le (.mul 17 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr234:FQ.R:=.le (.mul 4 (.v 14)) (.v 16)
private noncomputable def fr235:FQ.R:=.le (.mul 4 (.v 14)) (.v 8)
private noncomputable def fr236:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 3187124529 (.sub (.v 0) (.v 1))) (.mul 2864833791 (.v 1))) (.mul (-3672172515) (.v 2))) (.mul 1070463536 (.v 3))) (.mul 1149485084 (.sub (.v 4) (.v 5)))) (.mul (-440409474) (.v 6))) (.mul (-1300853990) (.sub (.v 7) (.v 5)))) (.mul 52693436 (.sub (.add (.sub (.v 11) (.v 12)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 381760859 (.v 8))) (.mul 29245924 (.v 9))) (.mul 66593449 (.v 10))) (.k 0)
private noncomputable def fr237:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 12))
private noncomputable def fr238:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr239:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 3187124529 (.sub (.v 0) (.v 1))) (.mul 2864833791 (.v 1))) (.mul (-3672172515) (.v 2))) (.mul 1070463536 (.v 3))) (.mul 1149485084 (.sub (.v 4) (.v 5)))) (.mul (-440409474) (.v 6))) (.mul (-1300853990) (.sub (.v 7) (.v 5)))) (.mul 52693436 (.sub (.add (.sub (.v 12) (.v 13)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 381760859 (.v 8))) (.mul 29245924 (.v 9))) (.mul 66593449 (.v 10))) (.k 0)
private noncomputable def fr240:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 11) 0)
private noncomputable def fr241:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 13))
private noncomputable def fr242:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr243:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr244:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 11) (-1))
private noncomputable def fr245:FQ.R:=.le (.mulr (.v 11) 0) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr246:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr247:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr248:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 7)
private noncomputable def fr249:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 12)) (.v 6)) (.v 9)
private noncomputable def fr250:FQ.R:=.le (.mulr (.v 11) 1) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr251:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 12)) (.v 4))
private noncomputable def fr252:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 11))
private noncomputable def fr253:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 12)
private noncomputable def fr254:FQ.R:=.le (.v 11) (.v 14)
private noncomputable def fr255:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr256:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 12)) (.v 0))
private noncomputable def fr257:FQ.R:=.le (.v 11) (.mul 16 (.k 4))
private noncomputable def fr258:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr259:FQ.R:=.le (.mul 16 (.add (.k 4) (.k 1))) (.v 11)
private noncomputable def fr260:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr261:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr262:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr263:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr264:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 12) (.v 0))) (.v 6))
private noncomputable def fr265:FQ.R:=.eq (.v 8) (.k 0)
private noncomputable def fr266:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 11))
private noncomputable def fr267:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr268:FQ.R:=.le (.sub (.v 14) (.v 11)) (.v 8)
private noncomputable def fr269:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul 2 (.k 0))
private noncomputable def fr270:FQ.R:=.le (.v 12) (.add (.k 1) (.sub (.v 12) (.v 13)))
private noncomputable def fr271:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr272:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr273:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr274:FQ.R:=.le (.v 4) (.v 7)
private noncomputable def fr275:FQ.R:=.le (.mul 16 (.add (.k 4) (.k 1))) (.v 4)
private noncomputable def fr276:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def fr277:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr278:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 5))
private noncomputable def fr279:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr280:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr281:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr282:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 22))
private noncomputable def fr283:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr284:FQ.R:=.le (.mul 4 (.add (.k 5) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr285:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 26))
private noncomputable def fr286:FQ.R:=.le (.v 11) (.mul 16 (.k 5))
private noncomputable def fr287:FQ.R:=.le (.mul 2 (.add (.k 26) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr288:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul 2 (.k 1))
private noncomputable def fr289:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def fr290:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 6))
private noncomputable def fr291:FQ.R:=.le (.mul 4 (.add (.k 6) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr292:FQ.R:=.le (.mul 16 (.add (.k 5) (.k 1))) (.v 11)
private noncomputable def fr293:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr294:FQ.R:=.eq (.v 14) (.mul 2 (.v 11))
private noncomputable def fr295:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr296:FQ.R:=.eq (.v 14) (.mul 3 (.v 11))
private noncomputable def fr297:FQ.R:=.le (.mul 4 (.v 11)) (.v 8)
private noncomputable def fr298:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 12))
private noncomputable def fr299:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 12))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)))) (.mul 2 (.v 9))
private noncomputable def fr300:FQ.R:=.eq (.v 12) (.k 1)
private noncomputable def fr301:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 12))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr302:FQ.R:=.le (.v 12) (.k 4)
private noncomputable def fr303:FQ.R:=.le (.v 3) (.v 5)
private noncomputable def fr304:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 2))
private noncomputable def fr305:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 4)
private noncomputable def fr306:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 22))
private noncomputable def fr307:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fr308:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr309:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 6 (.v 7))
private noncomputable def fr310:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr311:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr312:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr313:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)) (.k 0)
private noncomputable def fr314:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr315:FQ.R:=.le (.mul 8 (.v 11)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr316:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr317:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1991208300 (.sub (.v 0) (.v 1))) (.mul 1352062800 (.v 1))) (.mul (-1824021700) (.v 2))) (.mul 587310200 (.v 3))) (.mul 919761900 (.sub (.v 4) (.v 5)))) (.mul (-1106455900) (.v 6))) (.mul (-51866600) (.sub (.v 7) (.v 5)))) (.mul 517420400 (.v 8))) (.mul 29600000 (.v 9))) (.mul 157659500 (.v 10))) (.mul 248362800 (.v 13))) (.mul 64365900 (.v 11))) (.mul 41393300 (.v 12))) (.k 0)
private noncomputable def fr318:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1991208300 (.sub (.v 0) (.v 1))) (.mul 1352062800 (.v 1))) (.mul (-1824021700) (.v 2))) (.mul 587310200 (.v 3))) (.mul 919761900 (.sub (.v 4) (.v 5)))) (.mul (-1106455900) (.v 6))) (.mul (-51866600) (.sub (.v 7) (.v 5)))) (.mul 517420400 (.v 8))) (.mul 29600000 (.v 9))) (.mul 157659500 (.v 10))) (.mul 248362800 (.v 14))) (.mul 64365900 (.v 11))) (.mul 41393300 (.v 12))) (.k 0)
private noncomputable def fr319:FQ.R:=.le (.mul (-6) (.v 13)) (.v 12)
private noncomputable def fr320:FQ.R:=.eq (.v 13) (.k 32)
private noncomputable def fr321:FQ.R:=.le (.v 13) (.v 14)
private noncomputable def fr322:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1991208300 (.sub (.v 0) (.v 1))) (.mul 1352062800 (.v 1))) (.mul (-1824021700) (.v 2))) (.mul 587310200 (.v 3))) (.mul 919761900 (.sub (.v 4) (.v 5)))) (.mul (-1106455900) (.v 6))) (.mul (-51866600) (.sub (.v 7) (.v 5)))) (.mul 517420400 (.v 8))) (.mul 29600000 (.v 9))) (.mul 157659500 (.v 10))) (.mul 248362800 (.v 15))) (.mul 64365900 (.v 11))) (.mul 41393300 (.v 12))) (.k 0)
private noncomputable def fr323:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr324:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr325:FQ.R:=.le (.mul (-4) (.v 13)) (.v 12)
private noncomputable def fr326:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 13)
private noncomputable def fr327:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr328:FQ.R:=.le (.neg (.v 13)) (.v 11)
private noncomputable def fr329:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1991208300 (.sub (.v 0) (.v 1))) (.mul 1352062800 (.v 1))) (.mul (-1824021700) (.v 2))) (.mul 587310200 (.v 3))) (.mul 919761900 (.sub (.v 4) (.v 5)))) (.mul (-1106455900) (.v 6))) (.mul (-51866600) (.sub (.v 7) (.v 5)))) (.mul 517420400 (.v 8))) (.mul 29600000 (.v 9))) (.mul 157659500 (.v 10))) (.mul 248362800 (.v 16))) (.mul 64365900 (.v 11))) (.mul 41393300 (.v 12))) (.k 0)
private noncomputable def fr330:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr331:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr332:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr333:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr334:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr335:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr336:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr337:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr338:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr339:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr340:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr341:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr342:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr343:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr344:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fr345:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fr346:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr347:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr348:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr349:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr350:FQ.R:=.le (.v 13) (.v 15)
private noncomputable def fr351:FQ.R:=.le (.mul 2 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr352:FQ.R:=.le (.k 1) (.add (.add (.add (.v 3) (.v 7)) (.v 0)) (.sub (.k 1) (.v 6)))
private noncomputable def fr353:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def fr354:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def fr355:FQ.R:=.le (.neg (.v 0)) (.v 2)
private noncomputable def fr356:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr357:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.v 6))
private noncomputable def fr358:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 3))
private noncomputable def fr359:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr360:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr361:FQ.R:=.le (.v 3) (.sub (.v 5) (.mul 2 (.v 4)))
private noncomputable def fr362:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr363:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr364:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr365:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr366:FQ.R:=.le (.add (.mul (-6) (.v 13)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fr367:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 13))
private noncomputable def fr368:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1991208300 (.sub (.v 0) (.v 1))) (.mul 1352062800 (.v 1))) (.mul (-1824021700) (.v 2))) (.mul 587310200 (.v 3))) (.mul 919761900 (.sub (.v 4) (.v 5)))) (.mul (-1106455900) (.v 6))) (.mul (-51866600) (.sub (.v 7) (.v 5)))) (.mul 517420400 (.v 8))) (.mul 2613526000 (.v 6))) (.mul 29600000 (.v 9))) (.mul 157659500 (.v 10))) (.mul (-878363050) (.v 14))) (.mul 248362800 (.v 15))) (.mul 64365900 (.v 11))) (.mul 41393300 (.v 12))) (.k 0)
private noncomputable def fr369:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr370:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1991208300 (.sub (.v 0) (.v 1))) (.mul 1352062800 (.v 1))) (.mul (-1824021700) (.v 2))) (.mul 587310200 (.v 3))) (.mul 919761900 (.sub (.v 4) (.v 5)))) (.mul (-1106455900) (.v 6))) (.mul (-51866600) (.sub (.v 7) (.v 5)))) (.mul 517420400 (.v 8))) (.mul 2613526000 (.v 6))) (.mul 29600000 (.v 9))) (.mul 157659500 (.v 10))) (.mul (-878363050) (.v 15))) (.mul 248362800 (.v 16))) (.mul 64365900 (.v 11))) (.mul 41393300 (.v 12))) (.k 0)
private noncomputable def fr371:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr372:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr373:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 13)
private noncomputable def fr374:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr375:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 13))
private noncomputable def fr376:FQ.R:=.le (.mul 3 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr377:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1991208300 (.sub (.v 0) (.v 1))) (.mul 1352062800 (.v 1))) (.mul (-1824021700) (.v 2))) (.mul 587310200 (.v 3))) (.mul 919761900 (.sub (.v 4) (.v 5)))) (.mul (-1106455900) (.v 6))) (.mul (-51866600) (.sub (.v 7) (.v 5)))) (.mul 517420400 (.v 8))) (.mul 2613526000 (.v 6))) (.mul 29600000 (.v 9))) (.mul 157659500 (.v 10))) (.mul (-878363050) (.v 15))) (.mul 248362800 (.v 17))) (.mul 64365900 (.v 11))) (.mul 41393300 (.v 12))) (.k 0)
private noncomputable def fr378:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr379:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr380:FQ.R:=.le (.v 16) (.v 13)
private noncomputable def fr381:FQ.R:=.le (.mul (-2) (.v 13)) (.v 12)
private noncomputable def fr382:FQ.R:=.le (.sub (.v 16) (.v 13)) (.v 11)
private noncomputable def fr383:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1991208300 (.sub (.v 0) (.v 1))) (.mul 1352062800 (.v 1))) (.mul (-1824021700) (.v 2))) (.mul 587310200 (.v 3))) (.mul 919761900 (.sub (.v 4) (.v 5)))) (.mul (-1106455900) (.v 6))) (.mul (-51866600) (.sub (.v 7) (.v 5)))) (.mul 517420400 (.v 8))) (.mul 2613526000 (.v 6))) (.mul 29600000 (.v 9))) (.mul 157659500 (.v 10))) (.mul (-878363050) (.v 14))) (.mul 248362800 (.v 16))) (.mul 64365900 (.v 11))) (.mul 41393300 (.v 12))) (.k 0)
private noncomputable def fr384:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr385:FQ.R:=.le (.sub (.v 15) (.v 13)) (.v 11)
private noncomputable def fr386:FQ.R:=.le (.v 15) (.v 13)
private noncomputable def fr387:FQ.R:=.le (.v 16) (.mul 2 (.v 13))
private noncomputable def fr388:FQ.R:=.le (.mul 0 (.v 13)) (.v 12)
private noncomputable def fr389:FQ.R:=.le (.v 15) (.mul 2 (.v 13))
private noncomputable def fr390:FQ.R:=.le (.v 16) (.mul 3 (.v 13))
private noncomputable def fr391:FQ.R:=.le (.mul 7 (.v 13)) (.v 12)
private noncomputable def fr392:FQ.R:=.le (.v 15) (.mul 3 (.v 13))
private noncomputable def fr393:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr394:FQ.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def fr395:FQ.R:=.eq (.v 14) (.v 13)
private noncomputable def fr396:FQ.R:=.le (.sub (.v 14) (.v 13)) (.v 8)
private noncomputable def fr397:FQ.R:=.le (.mul 15 (.v 13)) (.v 12)
private noncomputable def fr398:FQ.R:=.le (.sub (.v 15) (.v 13)) (.v 8)
private noncomputable def fr399:FQ.R:=.le (.add (.mul (-4) (.v 13)) (.mul 2 (.v 16))) (.v 12)
private noncomputable def fr400:FQ.R:=.le (.mul 2 (.v 13)) (.v 15)
private noncomputable def fr401:FQ.R:=.le (.add (.mul (-4) (.v 13)) (.mul 2 (.v 15))) (.v 12)
private noncomputable def fr402:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 14)) (.v 13))
private noncomputable def fr403:FQ.R:=.le (.mul 2 (.v 13)) (.v 14)
private noncomputable def fr404:FQ.R:=.eq (.v 1) (.k 32)
private noncomputable def fr405:FQ.R:=.le (.sub (.v 2) (.v 1)) (.v 0)
private noncomputable def fr406:FQ.R:=.eq (.v 0) (.k 0)
private noncomputable def fr407:FQ.R:=.le (.mul 2 (.v 1)) (.v 2)
private noncomputable def fr408:FQ.R:=.eq (.v 14) (.mul 3 (.v 13))
private noncomputable def fr409:FQ.R:=.le (.mul 4 (.v 13)) (.v 14)
private noncomputable def fr410:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 0 (.v 7))
private noncomputable def fr411:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 5))
private noncomputable def fr412:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def fr413:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 13))
private noncomputable def fr414:FQ.R:=.le (.mul 3 (.v 13)) (.v 12)
private noncomputable def fr415:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr416:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 11))
private noncomputable def fr417:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 13))
private noncomputable def fr418:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fr419:FQ.R:=.eq (.v 15) (.v 13)
private noncomputable def fr420:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr421:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr422:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fr423:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1991208300 (.sub (.v 0) (.v 1))) (.mul 1352062800 (.v 1))) (.mul (-1824021700) (.v 2))) (.mul 587310200 (.v 3))) (.mul 919761900 (.sub (.v 4) (.v 5)))) (.mul (-1106455900) (.v 6))) (.mul (-51866600) (.sub (.v 7) (.v 5)))) (.mul 517420400 (.v 8))) (.mul 2613526000 (.v 6))) (.mul 29600000 (.v 9))) (.mul 157659500 (.v 10))) (.mul (-878363050) (.v 16))) (.mul 248362800 (.v 17))) (.mul 64365900 (.v 11))) (.mul 41393300 (.v 12))) (.k 0)
private noncomputable def fr424:FQ.R:=.eq (.v 16) (.v 13)
private noncomputable def fr425:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 14)) (.v 4))
private noncomputable def fr426:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr427:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr428:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr429:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr430:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 12))
private noncomputable def fr431:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr432:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr433:FQ.R:=.le (.v 14) (.k 2)
private noncomputable def fr434:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 14)
private noncomputable def fr435:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 12))
private noncomputable def fr436:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr437:FQ.R:=.le (.sub (.v 16) (.v 13)) (.v 8)
private noncomputable def fr438:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr439:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 13))
private noncomputable def fr440:FQ.R:=.le (.k 3) (.v 0)
private noncomputable def fr441:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr442:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr443:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)))) (.mul 2 (.v 9))
private noncomputable def fr444:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def fr445:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr446:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr447:FQ.R:=.le (.mul 7 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr448:FQ.R:=.eq (.v 15) (.mul 2 (.v 13))
private noncomputable def fr449:FQ.R:=.le (.mul 11 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr450:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr451:FQ.R:=.le (.mul 4 (.v 13)) (.v 8)
private noncomputable def fr452:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1684235600 (.sub (.v 0) (.v 1))) (.mul 1925738800 (.v 1))) (.mul (-1808694200) (.v 2))) (.mul 559830500 (.v 3))) (.mul 934628800 (.sub (.v 4) (.v 5)))) (.mul (-805080000) (.v 6))) (.mul 558256100 (.v 7))) (.mul 27939306 (.v 8))) (.mul 182850500 (.v 9))) (.mul 270492500 (.v 13))) (.mul 44542068 (.v 10))) (.mul 10535200 (.v 11))) (.mul 44568096 (.v 12))) (.k 0)
private noncomputable def fr453:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1684235600 (.sub (.v 0) (.v 1))) (.mul 1925738800 (.v 1))) (.mul (-1808694200) (.v 2))) (.mul 559830500 (.v 3))) (.mul 934628800 (.sub (.v 4) (.v 5)))) (.mul (-805080000) (.v 6))) (.mul 558256100 (.v 7))) (.mul 27939306 (.v 8))) (.mul 182850500 (.v 9))) (.mul 270492500 (.v 14))) (.mul 44542068 (.v 10))) (.mul 10535200 (.v 11))) (.mul 44568096 (.v 12))) (.k 0)
private noncomputable def fr454:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fr455:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1684235600 (.sub (.v 0) (.v 1))) (.mul 1925738800 (.v 1))) (.mul (-1808694200) (.v 2))) (.mul 559830500 (.v 3))) (.mul 934628800 (.sub (.v 4) (.v 5)))) (.mul (-805080000) (.v 6))) (.mul 558256100 (.v 8))) (.mul 27939306 (.v 9))) (.mul 182850500 (.v 10))) (.mul 270492500 (.v 16))) (.mul 44542068 (.v 11))) (.mul 10535200 (.v 12))) (.mul 44568096 (.v 13))) (.k 0)
private noncomputable def fr456:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fr457:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1684235600 (.sub (.v 0) (.v 1))) (.mul 1925738800 (.v 1))) (.mul (-1808694200) (.v 2))) (.mul 559830500 (.v 3))) (.mul 934628800 (.sub (.v 4) (.v 5)))) (.mul (-805080000) (.v 6))) (.mul 558256100 (.v 8))) (.mul 27939306 (.v 9))) (.mul 182850500 (.v 10))) (.mul 270492500 (.v 17))) (.mul 44542068 (.v 11))) (.mul 10535200 (.v 12))) (.mul 44568096 (.v 13))) (.k 0)
private noncomputable def fr458:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1684235600 (.sub (.v 0) (.v 1))) (.mul 1925738800 (.v 1))) (.mul (-1808694200) (.v 2))) (.mul 559830500 (.v 3))) (.mul 934628800 (.sub (.v 4) (.v 5)))) (.mul (-805080000) (.v 6))) (.mul 558256100 (.v 8))) (.mul 27939306 (.v 9))) (.mul 182850500 (.v 10))) (.mul 270492500 (.v 15))) (.mul 44542068 (.v 11))) (.mul 10535200 (.v 12))) (.mul 44568096 (.v 13))) (.k 0)
private noncomputable def fr459:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def fr460:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def fr461:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr462:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 14))
private noncomputable def fr463:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr464:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1684235600 (.sub (.v 0) (.v 1))) (.mul 1925738800 (.v 1))) (.mul (-1808694200) (.v 2))) (.mul 559830500 (.v 3))) (.mul 934628800 (.sub (.v 4) (.v 5)))) (.mul (-805080000) (.v 6))) (.mul 558256100 (.v 8))) (.mul 27939306 (.v 9))) (.mul 182850500 (.v 10))) (.mul (-878285317) (.v 15))) (.mul 270492500 (.v 16))) (.mul 44542068 (.v 11))) (.mul 10535200 (.v 12))) (.mul 44568096 (.v 13))) (.k 0)
private noncomputable def fr465:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1684235600 (.sub (.v 0) (.v 1))) (.mul 1925738800 (.v 1))) (.mul (-1808694200) (.v 2))) (.mul 559830500 (.v 3))) (.mul 934628800 (.sub (.v 4) (.v 5)))) (.mul (-805080000) (.v 6))) (.mul 558256100 (.v 8))) (.mul 27939306 (.v 9))) (.mul 182850500 (.v 10))) (.mul (-878285317) (.v 16))) (.mul 270492500 (.v 17))) (.mul 44542068 (.v 11))) (.mul 10535200 (.v 12))) (.mul 44568096 (.v 13))) (.k 0)
private noncomputable def fr466:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr467:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1684235600 (.sub (.v 0) (.v 1))) (.mul 1925738800 (.v 1))) (.mul (-1808694200) (.v 2))) (.mul 559830500 (.v 3))) (.mul 934628800 (.sub (.v 4) (.v 5)))) (.mul (-805080000) (.v 6))) (.mul 558256100 (.v 8))) (.mul 27939306 (.v 9))) (.mul 182850500 (.v 10))) (.mul (-878285317) (.v 16))) (.mul 270492500 (.v 18))) (.mul 44542068 (.v 11))) (.mul 10535200 (.v 12))) (.mul 44568096 (.v 13))) (.k 0)
private noncomputable def fr468:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr469:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def fr470:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1684235600 (.sub (.v 0) (.v 1))) (.mul 1925738800 (.v 1))) (.mul (-1808694200) (.v 2))) (.mul 559830500 (.v 3))) (.mul 934628800 (.sub (.v 4) (.v 5)))) (.mul (-805080000) (.v 6))) (.mul 558256100 (.v 7))) (.mul 27939306 (.v 8))) (.mul 182850500 (.v 9))) (.mul (-878285317) (.v 14))) (.mul 270492500 (.v 16))) (.mul 44542068 (.v 10))) (.mul 10535200 (.v 11))) (.mul 44568096 (.v 12))) (.k 0)
private noncomputable def fr471:FQ.R:=.le (.sub (.v 15) (.v 13)) (.v 10)
private noncomputable def fr472:FQ.R:=.le (.sub (.v 15) (.mul 2 (.v 13))) (.v 11)
private noncomputable def fr473:FQ.R:=.le (.mul 7 (.v 14)) (.v 13)
private noncomputable def fr474:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1684235600 (.sub (.v 0) (.v 1))) (.mul 1925738800 (.v 1))) (.mul (-1808694200) (.v 2))) (.mul 559830500 (.v 3))) (.mul 934628800 (.sub (.v 4) (.v 5)))) (.mul (-805080000) (.v 6))) (.mul 558256100 (.v 8))) (.mul 27939306 (.v 9))) (.mul 182850500 (.v 10))) (.mul (-878285317) (.v 15))) (.mul 270492500 (.v 17))) (.mul 44542068 (.v 11))) (.mul 10535200 (.v 12))) (.mul 44568096 (.v 13))) (.k 0)
private noncomputable def fr475:FQ.R:=.le (.mul 15 (.v 14)) (.v 13)
private noncomputable def fr476:FQ.R:=.le (.sub (.v 14) (.v 13)) (.v 7)
private noncomputable def fr477:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1684235600 (.sub (.v 0) (.v 1))) (.mul 1925738800 (.v 1))) (.mul (-1808694200) (.v 2))) (.mul 559830500 (.v 3))) (.mul 934628800 (.sub (.v 4) (.v 5)))) (.mul (-805080000) (.v 6))) (.mul 558256100 (.v 7))) (.mul 27939306 (.v 8))) (.mul 182850500 (.v 9))) (.mul (-878285317) (.v 14))) (.mul 270492500 (.v 15))) (.mul 44542068 (.v 10))) (.mul 10535200 (.v 11))) (.mul 44568096 (.v 12))) (.k 0)
private noncomputable def fr478:FQ.R:=.le (.mul 4 (.v 14)) (.v 10)
private noncomputable def fr479:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr480:FQ.R:=.le (.mul 3 (.v 13)) (.v 11)
private noncomputable def fr481:FQ.R:=.le (.add (.mul (-4) (.v 14)) (.mul 2 (.v 17))) (.v 13)
private noncomputable def fr482:FQ.R:=.le (.add (.mul (-4) (.v 14)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def fr483:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def fr484:FQ.R:=.eq (.v 7) (.v 14)
private noncomputable def fr485:FQ.R:=.eq (.v 15) (.mul 3 (.v 14))
private noncomputable def fr486:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr487:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr488:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr489:FQ.R:=.le (.mul 3 (.v 14)) (.v 13)
private noncomputable def fr490:FQ.R:=.le (.v 14) (.mul 16 (.k 4))
private noncomputable def fr491:FQ.R:=.le (.mul 16 (.add (.k 4) (.k 1))) (.v 14)
private noncomputable def fr492:FQ.R:=.le (.v 14) (.mul 16 (.k 5))
private noncomputable def fr493:FQ.R:=.le (.mul 16 (.add (.k 5) (.k 1))) (.v 14)
private noncomputable def fr494:FQ.R:=.le (.v 9) (.k 213)
private noncomputable def fr495:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 9)
private noncomputable def fr496:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr497:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1684235600 (.sub (.v 0) (.v 1))) (.mul 1925738800 (.v 1))) (.mul (-1808694200) (.v 2))) (.mul 559830500 (.v 3))) (.mul 934628800 (.sub (.v 4) (.v 5)))) (.mul (-805080000) (.v 6))) (.mul 558256100 (.v 7))) (.mul 27939306 (.v 8))) (.mul 182850500 (.v 9))) (.mul (-878285317) (.v 15))) (.mul 270492500 (.v 16))) (.mul 44542068 (.v 10))) (.mul 10535200 (.v 11))) (.mul 44568096 (.v 12))) (.k 0)
private noncomputable def fr498:FQ.R:=.le (.mul (-2) (.v 13)) (.v 11)
private noncomputable def fr499:FQ.R:=.eq (.v 7) (.v 15)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr45,fr46],[1,1]⟩,⟨[fr46,fr45],[1,1]⟩,⟨[fr134,fr46],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr139,fr45,fr140],[1,1,1]⟩,⟨[fr427,fr46,fr428],[1,2,1]⟩,⟨[fr140,fr440,fr441],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr13,fr187,fr125,fr188],[2,1,3,1]⟩,⟨[fr125,fr13,fr215,fr187],[3,3,1,1]⟩,⟨[fr188,fr125,fr13,fr187],[1,3,2,1]⟩,⟨[fr308,fr188,fr134,fr187],[3,1,2,1]⟩,⟨[fr404,fr405,fr406,fr407],[(-1),1,1,1]⟩,⟨[fr406,fr407,fr483,fr405],[1,1,1,1]⟩,⟨[fr13,fr187,fr188,fr125],[2,1,1,3]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr46,fr131,fr68,fr11,fr132,fr133],[3,2,3,4,1,2]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr196,fr197,fr133,fr198,fr199,fr13],[1,(-3),2,1,1,1]⟩,⟨[fr199,fr198,fr133,fr13,fr197,fr196],[1,1,2,1,(-3),1]⟩,⟨[fr303,fr304,fr305,fr306,fr307,fr46,fr308],[4,1,3,6,4,3,5]⟩,⟨[fr196,fr197,fr13,fr133,fr198,fr199],[1,(-3),1,2,1,1]⟩,⟨[fr133,fr197,fr13,fr199,fr196,fr198],[2,(-3),1,1,1,1]⟩,⟨[fr361,fr198,fr362,fr11,fr141,fr19,fr22],[2,2,1,1,(-7),3,5]⟩,⟨[fr197,fr196,fr199,fr13,fr198,fr133],[(-3),1,1,1,1,2]⟩,⟨[fr11,fr141,fr362,fr19,fr22,fr198,fr361],[1,(-7),1,3,5,2,2]⟩,⟨[fr13,fr198,fr196,fr199,fr133,fr197],[1,1,1,1,2,(-3)]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr133,fr40,fr189,fr190,fr191,fr192,fr193,fr188],[19,6,2,3,12,(-8),8,3]⟩,⟨[fr56,fr190,fr192,fr224,fr189,fr133,fr225,fr188],[6,3,(-16),12,2,19,(-8),3]⟩,⟨[fr133,fr192,fr225,fr190,fr224,fr188,fr189,fr56],[19,(-16),(-8),3,12,3,2,6]⟩,⟨[fr189,fr40,fr260,fr215,fr133,fr11,fr261,fr193],[1,3,6,3,5,3,4,4]⟩,⟨[fr193,fr215,fr40,fr11,fr224,fr262,fr261,fr189],[4,3,3,3,6,5,4,1]⟩,⟨[fr11,fr189,fr40,fr133,fr215,fr224,fr275,fr193],[3,1,3,5,3,6,4,4]⟩,⟨[fr281,fr261,fr189,fr282,fr193,fr283,fr11,fr262],[3,4,1,6,4,3,3,8]⟩,⟨[fr40,fr149,fr11,fr215,fr355,fr356,fr357,fr358],[4,(-1),4,4,4,4,1,4]⟩,⟨[fr11,fr189,fr215,fr133,fr260,fr40,fr261,fr193],[3,1,3,5,6,3,4,4]⟩,⟨[fr133,fr11,fr189,fr281,fr40,fr193,fr224,fr275],[8,3,1,3,3,4,6,4]⟩,⟨[fr283,fr281,fr193,fr189,fr261,fr133,fr11,fr224],[3,3,4,1,4,8,3,6]⟩,⟨[fr40,fr261,fr215,fr189,fr11,fr133,fr260,fr193],[3,4,3,1,3,5,6,4]⟩,⟨[fr193,fr11,fr260,fr189,fr215,fr133,fr261,fr40],[4,3,6,1,3,5,4,3]⟩,⟨[fr133,fr193,fr188,fr56,fr224,fr261,fr189,fr190],[19,8,3,6,12,8,2,3]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr261,fr271,fr272,fr273,fr224,fr215,fr133,fr274,fr11],[4,1,3,3,6,3,5,4,3]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr12,fr54,fr55,fr56,fr57,fr11,fr58,fr59,fr60,fr61],[59,1,(-1),48,2,2,1,(-1),43,4]⟩,⟨[fr11,fr62,fr55,fr63,fr64,fr65,fr66,fr67,fr68,fr69],[273,60,(-10),3,60,15,(-10),1,158,153]⟩,⟨[fr56,fr58,fr55,fr61,fr12,fr59,fr57,fr60,fr11,fr54],[48,1,(-1),4,59,(-1),2,43,2,1]⟩,⟨[fr65,fr63,fr62,fr55,fr64,fr68,fr69,fr66,fr11,fr67],[15,3,60,(-10),60,158,153,(-10),273,1]⟩,⟨[fr145,fr146,fr147,fr148,fr19,fr149,fr150,fr151,fr11,fr12],[5,1,2,1,6,(-2),2,(-1),2,14]⟩,⟨[fr152,fr148,fr151,fr145,fr149,fr11,fr19,fr150,fr12,fr147],[1,1,(-1),5,(-1),2,6,2,14,2]⟩,⟨[fr19,fr145,fr152,fr150,fr147,fr12,fr148,fr11,fr151,fr149],[6,5,1,2,2,14,1,2,(-1),(-1)]⟩,⟨[fr488,fr145,fr148,fr151,fr152,fr147,fr150,fr11,fr19,fr12],[1,5,1,(-1),1,2,2,2,6,14]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr159,fr160,fr161,fr162,fr57,fr163,fr11,fr13,fr164,fr55,fr24],[2,1,(-2),2,2,6,2,10,4,(-1),22]⟩,⟨[fr162,fr55,fr19,fr12,fr160,fr165,fr161,fr40,fr57,fr11,fr164],[2,(-1),6,14,1,2,(-2),2,2,2,4]⟩,⟨[fr19,fr162,fr160,fr57,fr161,fr40,fr164,fr55,fr12,fr165,fr11],[6,2,1,2,(-2),2,4,(-1),14,2,2]⟩,⟨[fr12,fr164,fr161,fr11,fr170,fr14,fr171,fr19,fr57,fr55,fr24],[14,12,(-6),2,1,6,10,6,2,(-7),10]⟩,⟨[fr216,fr217,fr218,fr219,fr188,fr220,fr55,fr68,fr221,fr222,fr223],[1,72,10,1,21,2,134,61,122,61,103]⟩,⟨[fr57,fr13,fr162,fr163,fr159,fr11,fr24,fr161,fr309,fr221,fr310],[2,10,2,6,2,2,22,(-2),1,(-4),2]⟩,⟨[fr12,fr162,fr11,fr312,fr165,fr57,fr309,fr24,fr310,fr161,fr221],[14,2,2,6,2,2,1,4,2,(-2),(-4)]⟩,⟨[fr165,fr57,fr310,fr162,fr221,fr12,fr24,fr161,fr312,fr11,fr309],[2,2,2,2,(-4),14,4,(-2),6,2,1]⟩,⟨[fr410,fr40,fr411,fr55,fr19,fr162,fr11,fr14,fr164,fr57,fr12],[3,1,1,(-4),21,18,6,3,4,6,45]⟩,⟨[fr126,fr312,fr12,fr161,fr57,fr164,fr14,fr11,fr416,fr170,fr55],[16,6,14,(-6),2,12,6,2,10,1,(-7)]⟩,⟨[fr14,fr171,fr11,fr12,fr164,fr161,fr170,fr19,fr24,fr57,fr55],[6,10,2,14,12,(-6),1,6,10,2,(-7)]⟩,⟨[fr164,fr420,fr57,fr161,fr19,fr170,fr55,fr11,fr24,fr141,fr416],[12,(-6),2,(-6),6,1,(-7),2,10,(-14),10]⟩,⟨[fr12,fr430,fr170,fr57,fr312,fr164,fr11,fr431,fr126,fr55,fr161],[14,10,1,2,6,12,2,6,16,(-7),(-6)]⟩,⟨[fr19,fr14,fr162,fr310,fr57,fr410,fr40,fr12,fr411,fr164,fr11],[21,3,18,4,6,3,1,45,1,4,6]⟩]
private theorem frk8:FQ.allOk 10 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr236,fr6,fr237,fr9,fr34,fr22,fr10,fr11,fr13,fr5,fr40,fr17,fr14],[2,999,105386872,58491848,343960642,767724725,1070463536,425882060,1631614006,1531244444,91966066,650426495,763521718]⟩,⟨[fr236,fr40,fr22,fr5,fr9,fr10,fr14,fr13,fr11,fr237,fr6,fr34,fr17],[2,91966066,767724725,1531244444,58491848,1070463536,763521718,1631614006,425882060,105386872,999,343960642,650426495]⟩,⟨[fr236,fr5,fr6,fr10,fr40,fr22,fr237,fr17,fr34,fr14,fr11,fr9,fr13],[2,1531244444,999,1070463536,91966066,767724725,105386872,650426495,343960642,763521718,425882060,58491848,1631614006]⟩,⟨[fr236,fr40,fr238,fr14,fr94,fr9,fr11,fr34,fr43,fr237,fr10,fr22,fr13],[1,45982034,765622222,381760859,1531245443,29245924,212941030,171980321,1971654917,52693436,535231768,383862862,2347052446]⟩]
private theorem frk9:FQ.allOk 13 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,29088900,21312700,45380500,(-510476600),859544300,157988850,170567800,499126450,27595100,2000,2000,199396300,1094711500,24184400]⟩,⟨[fr239,fr8,fr14,fr10,fr34,fr40,fr9,fr13,fr11,fr240,fr49,fr241,fr125],[3,1917210808,1145282577,2371317526,515940963,137946102,87737772,2447421009,1404445312,765622222,595982386,158080308,1531247441]⟩,⟨[fr239,fr34,fr10,fr13,fr31,fr241,fr242,fr14,fr40,fr9,fr243,fr244,fr11,fr141],[3,515940963,2371317526,2447421009,1321228422,158080308,765622222,1145282577,137946102,87737772,1917210808,765622222,1404445312,1531247441]⟩,⟨[fr239,fr241,fr40,fr245,fr246,fr34,fr243,fr9,fr14,fr247,fr13,fr141,fr31],[1,52693436,45982034,535231768,322290738,171980321,2219948620,29245924,381760859,2371317526,2864833791,3672172515,440409474]⟩,⟨[fr239,fr141,fr11,fr241,fr248,fr40,fr9,fr10,fr240,fr19,fr14,fr31,fr34],[1,(-910523126),787683572,52693436,958605404,45982034,29245924,1109974310,574742542,142798401,381760859,440409474,171980321]⟩,⟨[fr239,fr14,fr10,fr28,fr249,fr13,fr250,fr242,fr2,fr238,fr19,fr121,fr241,fr31,fr34],[6,2290565154,1933744428,22991017,106502493,9670223542,603596492,603596492,106502493,6404522808,14298057378,779940000,316160616,2535954351,480097518]⟩,⟨[fr239,fr19,fr14,fr257,fr49,fr11,fr10,fr258,fr34,fr241,fr252,fr40,fr13,fr9],[3,1531247441,1145282577,1531244444,595982386,1404445312,2371317526,1917210808,515940963,158080308,382811111,137946102,3978668450,87737772]⟩,⟨[fr317,fr40,fr34,fr2,fr6,fr246,fr14,fr1,fr9,fr3,fr10,fr5,fr4,fr8,fr13],[1,78389000,157659500,41393300,473142150,438837400,517420400,248362800,29600000,64365900,200308100,38252500,(-186694000),595061250,913194100]⟩,⟨[fr452,fr13,fr40,fr22,fr9,fr34,fr51,fr3,fr2,fr14,fr17,fr1,fr148,fr11,fr6],[1,1124405100,874065400,30281700,182850500,44542068,559830500,10535200,44568096,27939306,99267100,270492500,558256100,241503200,904347100]⟩]
private theorem frk10:FQ.allOk 14 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr0,fr18,fr79,fr31,fr19,fr10,fr13,fr11,fr7,fr14,fr80,fr21,fr81,fr9,fr25,fr82],[3,63938100,87266700,4549978800,1120899700,859550300,1574144000,859550300,511703400,72553200,947933100,136141500,2830890200,82785300,(-228819450),492837150]⟩,⟨[fr239,fr241,fr242,fr43,fr9,fr10,fr251,fr13,fr40,fr34,fr252,fr253,fr11,fr14,fr12,fr254],[5,263467180,4207004,2202047370,146229620,4591266146,(-1917210808),2161824207,5981542594,859901605,957553653,1917210808,2979812456,1908804295,1921412817,3834421616]⟩,⟨[fr239,fr241,fr255,fr10,fr9,fr14,fr11,fr254,fr256,fr12,fr242,fr34,fr251,fr40,fr252,fr31],[12,632321232,489226798,6222042092,350951088,4581130308,12144237272,9789684036,4894842018,401466260,401478248,2063763852,(-4894842018),551784408,2347051447,879298468]⟩,⟨[fr239,fr252,fr31,fr40,fr12,fr251,fr34,fr254,fr259,fr14,fr10,fr9,fr241,fr13,fr256,fr11],[5,957553653,284836562,229910170,4202009,(-1917210808),859901605,3834421616,4207004,1908804295,2674055338,146229620,263467180,244613399,1917210808,4897023264]⟩,⟨[fr239,fr263,fr264,fr265,fr246,fr251,fr242,fr249,fr46,fr266,fr267,fr268,fr49,fr125,fr241,fr40],[54,15460008420,56041542544,98754086198,17403699852,171767671380,11054898808,1063338933,46387109841,(-21737345232),515940963,119369172584,20442466276,198297315810,2845445544,7642439466]⟩,⟨[fr239,fr268,fr49,fr267,fr257,fr266,fr40,fr269,fr270,fr125,fr251,fr246,fr134,fr208,fr249,fr265],[18,114511780920,100216726332,171980321,71037090456,(-7245781744),2547479822,55093060696,56041542544,66099105270,57255890460,5801233284,40579172597,106929748948,354446311,107640085458]⟩,⟨[fr239,fr246,fr249,fr257,fr270,fr251,fr211,fr13,fr267,fr17,fr40,fr269,fr266,fr125,fr268,fr265],[18,5801233284,354446311,71037090456,56041542544,57255890460,106929748948,40579172597,171980321,100216726332,2547479822,55093060696,(-7245781744),66099105270,114511780920,107640085458]⟩,⟨[fr239,fr276,fr277,fr278,fr266,fr246,fr242,fr94,fr268,fr264,fr265,fr251,fr267,fr126,fr125,fr43],[3,158080308,1331484438,1063338933,(-1680225372),966872214,1244287820,3345028665,8837064412,3979843346,7691781835,12378218898,87737772,1111354044,7671488880,1579209319]⟩,⟨[fr239,fr251,fr266,fr246,fr270,fr268,fr267,fr19,fr211,fr49,fr278,fr265,fr126,fr257,fr125,fr279],[1,198923056,(-560075124),322290738,52693436,3539566040,29245924,1062316119,446988708,1723668818,354446311,3157805181,370451348,179115296,2609856396,785429982]⟩,⟨[fr239,fr270,fr17,fr249,fr265,fr268,fr257,fr279,fr267,fr246,fr94,fr280,fr266,fr125,fr40,fr251],[90,4742409240,42862766293,1772231555,207642063114,242000540424,24627088104,55093060696,859901605,29006166420,72569440495,38811198476,(-36228908720),257926085855,12737399110,10814148820]⟩,⟨[fr239,fr251,fr135,fr246,fr49,fr279,fr268,fr249,fr267,fr211,fr125,fr270,fr266,fr19,fr265,fr257],[90,10814148820,12737399110,29006166420,115432206788,55093060696,242000540424,1772231555,859901605,38811198476,257926085855,4742409240,(-36228908720),72569440495,207642063114,24627088104]⟩,⟨[fr239,fr251,fr249,fr266,fr257,fr94,fr135,fr280,fr125,fr270,fr268,fr17,fr246,fr267,fr265,fr279],[90,10814148820,1772231555,(-36228908720),24627088104,72569440495,12737399110,38811198476,257926085855,4742409240,242000540424,42862766293,29006166420,859901605,207642063114,55093060696]⟩,⟨[fr239,fr257,fr265,fr249,fr211,fr251,fr266,fr246,fr94,fr268,fr279,fr125,fr17,fr284,fr40,fr270],[5,1597478656,9471906321,146229620,2117959844,409696800,(-1630538660),1611453690,3410595535,11380710616,2640329254,14950267040,1932205067,859901605,1949713380,263467180]⟩,⟨[fr239,fr43,fr94,fr264,fr259,fr268,fr249,fr125,fr251,fr40,fr270,fr267,fr266,fr246,fr265,fr279],[54,5331299005,43541664297,38811198476,748226528,129675844864,1063338933,154755651513,122922084720,7642439466,2845445544,515940963,(-21737345232),17403699852,109060758478,9769117332]⟩,⟨[fr239,fr267,fr249,fr266,fr259,fr265,fr49,fr270,fr268,fr246,fr251,fr46,fr40,fr279,fr125,fr264],[54,515940963,1063338933,(-21737345232),748226528,109060758478,38210365292,2845445544,129675844864,17403699852,122922084720,43541664297,7642439466,9769117332,198297315810,38811198476]⟩,⟨[fr239,fr246,fr285,fr241,fr264,fr125,fr265,fr249,fr267,fr251,fr266,fr19,fr268,fr40,fr259,fr49],[54,17403699852,15460008420,2845445544,56041542544,151910205969,98754086198,1063338933,515940963,171767671380,(-21737345232),46387109841,119369172584,7642439466,11054898808,20442466276]⟩,⟨[fr239,fr49,fr286,fr287,fr40,fr246,fr134,fr288,fr249,fr125,fr268,fr251,fr265,fr267,fr270,fr266],[18,100216726332,71037090456,106929748948,2547479822,5801233284,40579172597,55093060696,354446311,66099105270,114511780920,57255890460,107640085458,171980321,56041542544,(-7245781744)]⟩,⟨[fr239,fr286,fr279,fr251,fr268,fr49,fr188,fr289,fr287,fr125,fr249,fr265,fr40,fr19,fr266,fr267],[90,18936197016,56041542544,6071739580,236309649336,108792833852,29006166420,4742409240,30274861844,282189843035,1772231555,201951172026,12737399110,48305683315,(-36228908720),859901605]⟩,⟨[fr239,fr290,fr289,fr268,fr286,fr249,fr265,fr287,fr246,fr19,fr267,fr279,fr251,fr125,fr266,fr49],[65,6368699555,3425073340,185952959008,11977822408,926128370,161138503173,22148231312,20948897970,60435952265,974856690,43588033842,5800411820,178255261210,(-28995856100),86498095006]⟩,⟨[fr239,fr19,fr286,fr268,fr279,fr266,fr49,fr287,fr249,fr265,fr40,fr289,fr125,fr246,fr291,fr251],[1,734812543,256263608,2212910000,538604538,(-326107732),994789310,328743784,29245924,1831149141,389942676,52693436,2937359972,322290738,171980321,29245924]⟩,⟨[fr239,fr19,fr251,fr264,fr268,fr246,fr265,fr292,fr267,fr266,fr125,fr249,fr279,fr49,fr270,fr40],[54,43541664297,122922084720,38811198476,129675844864,17403699852,109060758478,748226528,515940963,(-21737345232),154755651513,1063338933,9769117332,38210365292,2845445544,7642439466]⟩,⟨[fr239,fr12,fr13,fr31,fr40,fr251,fr241,fr293,fr266,fr9,fr11,fr10,fr137,fr2,fr242,fr294],[5,4202009,2161824207,2202047370,229910170,(-1917210808),263467180,(-1908804295),957553653,146229620,2979812456,4591266146,859901605,1917210808,5741129904,(-5743225911)]⟩,⟨[fr239,fr13,fr12,fr31,fr241,fr242,fr266,fr2,fr137,fr295,fr296,fr40,fr11,fr10,fr251,fr9],[15,6485472621,12606027,6606142110,790401540,28726654560,2872660959,5751632424,2579704815,1908804295,(-15320873438),689730510,8939437368,13773798438,(-5751632424),438688860]⟩,⟨[fr239,fr11,fr137,fr12,fr10,fr268,fr40,fr9,fr185,fr242,fr279,fr31,fr241,fr297,fr13],[1,212941030,171980321,258712245,535231768,254506240,45982034,29245924,447489422,254512236,63626560,313156354,52693436,127254619,815807003]⟩,⟨[fr239,fr268,fr264,fr298,fr246,fr125,fr265,fr34,fr242,fr251,fr40,fr13,fr299,fr270,fr31,fr266],[3,7385046784,2080430402,1015323822,966872214,11016517545,6239764207,515940963,64172288,7853384196,137946102,510716955,43868886,158080308,256121842,(-1241536512)]⟩,⟨[fr239,fr185,fr251,fr31,fr242,fr241,fr13,fr246,fr34,fr265,fr141,fr299,fr268,fr266,fr40,fr300],[3,5176184626,3692523392,1321228422,64172288,158080308,1575823535,966872214,515940963,6239764207,(-9688220959),43868886,7385046784,(-1241536512),137946102,3253834532]⟩,⟨[fr239,fr10,fr294,fr2,fr241,fr251,fr13,fr266,fr9,fr293,fr242,fr12,fr31,fr40,fr34,fr11],[5,4591266146,(-5743225911),1917210808,263467180,(-1917210808),2161824207,957553653,146229620,(-1908804295),5741129904,4202009,2202047370,229910170,859901605,2979812456]⟩,⟨[fr239,fr266,fr10,fr256,fr251,fr34,fr295,fr40,fr31,fr241,fr11,fr12,fr13,fr296,fr9,fr242],[15,2872660959,8022166014,5751632424,(-5751632424),2579704815,1908804295,689730510,854509686,790401540,14691069792,12606027,733840197,(-15320873438),438688860,28726654560]⟩,⟨[fr239,fr242,fr31,fr241,fr297,fr185,fr13,fr10,fr12,fr11,fr34,fr279,fr268,fr9,fr40],[1,254512236,313156354,52693436,127254619,447489422,815807003,535231768,258712245,212941030,171980321,63626560,254506240,29245924,45982034]⟩,⟨[fr239,fr31,fr40,fr246,fr265,fr266,fr125,fr34,fr268,fr251,fr241,fr242,fr301,fr19,fr264,fr263],[1,629973718,45982034,322290738,1589063145,(-413845504),3405294756,171980321,1970824004,3248695246,52693436,512249020,14622962,559336999,1131641622,736287386]⟩,⟨[fr239,fr13,fr211,fr125,fr266,fr288,fr34,fr257,fr49,fr268,fr301,fr251,fr270,fr265,fr40,fr246],[1,2835587867,6053562346,3964631755,(-413845504),3342231430,171980321,4014317468,5028234392,6497390492,14622962,3248695246,3394924866,6115629633,45982034,322290738]⟩,⟨[fr239,fr265,fr34,fr301,fr257,fr266,fr40,fr125,fr251,fr13,fr49,fr246,fr268,fr211,fr302,fr289],[1,6115629633,171980321,14622962,4014317468,(-413845504),45982034,3964631755,3248695246,2835587867,5028234392,322290738,6497390492,6053562346,3394924866,52693436]⟩]
private theorem frk11:FQ.allOk 15 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr239,fr265,fr40,fr125,fr301,fr280,fr49,fr279,fr270,fr34,fr266,fr268,fr46,fr251,fr246,fr257],[1,2104951917,45982034,3964631755,14622962,37545772,349110390,668446286,52693436,171980321,(-413845504),2486712776,506643563,(-93536184),322290738,3639752]⟩,⟨[fr239,fr125,fr301,fr34,fr49,fr268,fr246,fr279,fr265,fr266,fr270,fr46,fr251,fr259,fr40,fr264],[3,11893895265,43868886,515940963,897148082,7385046784,966872214,1892701542,6239764207,(-1241536512),158080308,1519930689,282578028,64172288,137946102,187728860]⟩,⟨[fr239,fr2,fr31,fr11,fr270,fr9,fr34,fr14,fr266,fr251,fr13,fr296,fr242,fr12,fr10,fr40],[5,2180677988,2202047370,2979812456,263467180,146229620,859901605,1908804295,957553653,(-1917210808),2161824207,(-3834421616),5757942930,4202009,4591266146,229910170]⟩,⟨[fr239,fr241,fr12,fr10,fr268,fr11,fr185,fr9,fr31,fr297,fr242,fr40,fr13,fr279,fr34],[1,52693436,258712245,535231768,254506240,212941030,447489422,29245924,313156354,127254619,254512236,45982034,815807003,63626560,171980321]⟩,⟨[fr239,fr264,fr242,fr270,fr268,fr265,fr251,fr94,fr246,fr34,fr31,fr311,fr279,fr13,fr40,fr266],[1,744981180,118877176,52693436,3241573568,2859812709,2433866596,3672172515,322290738,171980321,1520881301,29245924,338441274,1995691992,45982034,(-560075124)]⟩,⟨[fr239,fr264,fr254,fr270,fr313,fr242,fr13,fr11,fr314,fr94,fr9,fr34,fr279,fr40,fr10,fr295],[12,3001097148,11992,632321232,9635612676,11992,6905287149,2555292360,873479361,17501465955,350951088,2063763852,3764615868,551784408,6422781216,1527043436]⟩,⟨[fr239,fr279,fr13,fr264,fr10,fr11,fr270,fr297,fr242,fr34,fr40,fr313,fr9,fr94,fr268,fr31],[1,313717989,793810436,250091429,535231768,212941030,52693436,127254619,254512236,171980321,45982034,802967723,29245924,1531245443,254506240,291159787]⟩,⟨[fr239,fr266,fr311,fr242,fr270,fr13,fr279,fr265,fr40,fr246,fr251,fr94,fr34,fr268,fr264,fr31],[1,(-560075124),29245924,118877176,52693436,1995691992,338441274,2859812709,45982034,322290738,2433866596,3672172515,171980321,3241573568,744981180,1520881301]⟩,⟨[fr239,fr270,fr40,fr279,fr313,fr264,fr9,fr34,fr10,fr11,fr295,fr94,fr254,fr242,fr13,fr314],[12,632321232,551784408,3764615868,9635612676,3001097148,350951088,2063763852,6422781216,2555292360,1527043436,17501465955,11992,11992,6905287149,873479361]⟩,⟨[fr239,fr242,fr34,fr13,fr11,fr264,fr313,fr31,fr297,fr279,fr9,fr94,fr40,fr270,fr268,fr10],[1,254512236,171980321,793810436,212941030,250091429,802967723,291159787,127254619,313717989,29245924,1531245443,45982034,52693436,254506240,535231768]⟩,⟨[fr239,fr2,fr40,fr241,fr268,fr249,fr242,fr19,fr265,fr267,fr279,fr315,fr17,fr185,fr246,fr13],[54,3643043748,7642439466,2845445544,129675844864,1063338933,44222916992,159605854610,109060758478,515940963,32418961216,21737345232,44698854584,9672865300,17403699852,109575701021]⟩,⟨[fr239,fr10,fr137,fr31,fr270,fr293,fr249,fr294,fr279,fr19,fr40,fr12,fr11,fr185,fr242,fr251],[1,652215464,171980321,365849790,52693436,(-381760859),29245924,(-127254619),22656880,359828369,45982034,1578111558,329924726,570398462,254509238,81939360]⟩,⟨[fr239,fr40,fr10,fr256,fr9,fr137,fr241,fr31,fr268,fr11,fr251,fr296,fr264,fr242,fr185,fr13],[8,367856272,4277648139,4206005,233967392,1375842568,421547488,2496838822,3054086872,1707734245,3062486890,(-1018036952),1022230965,23984,3062490886,6518044014]⟩,⟨[fr239,fr242,fr137,fr297,fr31,fr241,fr13,fr12,fr185,fr9,fr268,fr40,fr10,fr279,fr11],[1,254512236,171980321,127254619,313156354,52693436,815807003,258712245,447489422,29245924,254506240,45982034,535231768,63626560,212941030]⟩,⟨[fr239,fr94,fr10,fr40,fr279,fr241,fr265,fr34,fr13,fr242,fr11,fr31,fr268,fr2,fr315,fr299],[1,2221770667,362600462,45982034,373686924,52693436,1112986837,171980321,1838494786,365614488,40309724,1914806293,1494747696,146229620,232545273,14622962]⟩,⟨[fr239,fr185,fr12,fr34,fr10,fr270,fr279,fr31,fr11,fr94,fr249,fr294,fr40,fr293,fr242,fr251],[1,570398462,1578111558,171980321,652215464,52693436,22656880,725678159,329924726,359828369,29245924,(-127254619),45982034,(-381760859),254509238,81939360]⟩,⟨[fr239,fr40,fr241,fr251,fr268,fr256,fr9,fr264,fr296,fr10,fr11,fr2,fr242,fr125,fr13,fr34],[1,45982034,52693436,765622222,381760859,121224923,29245924,319184551,(-127254619),414006845,334165953,70706508,2998,1531245443,502650649,171980321]⟩,⟨[fr239,fr185,fr40,fr31,fr268,fr141,fr296,fr13,fr9,fr241,fr11,fr300,fr242,fr10,fr251,fr34],[1,638369102,45982034,440409474,381760859,(-1022230965),(-127254619),943060123,29245924,52693436,212941030,127253120,2998,535231768,127253120,171980321]⟩,⟨[fr239,fr297,fr241,fr10,fr268,fr11,fr279,fr40,fr242,fr185,fr31,fr34,fr13,fr9,fr12],[1,127254619,52693436,535231768,254506240,212941030,63626560,45982034,254512236,447489422,313156354,171980321,815807003,29245924,258712245]⟩,⟨[fr239,fr9,fr265,fr185,fr40,fr242,fr279,fr17,fr301,fr315,fr270,fr268,fr34,fr19,fr246,fr13],[15,280608552,23715926315,3509248130,689730510,8994779200,7360584800,4953421330,79040154,4804639800,790401540,29442339200,2579704815,42626398285,4834361070,45128652712]⟩,⟨[fr239,fr185,fr249,fr251,fr279,fr19,fr34,fr40,fr10,fr242,fr31,fr294,fr270,fr11,fr12,fr293],[1,570398462,29245924,81939360,22656880,359828369,171980321,45982034,652215464,254509238,365849790,(-127254619),52693436,329924726,1578111558,(-381760859)]⟩,⟨[fr239,fr242,fr13,fr268,fr241,fr264,fr125,fr174,fr40,fr9,fr296,fr256,fr251,fr10,fr34,fr11],[1,2998,479081813,381760859,52693436,319184551,1554814279,23568836,45982034,29245924,(-127254619),191931431,765622222,343300337,171980321,404872461]⟩,⟨[fr239,fr11,fr9,fr297,fr34,fr268,fr185,fr12,fr10,fr242,fr270,fr40,fr279,fr316,fr31,fr13],[1,212941030,29245924,127254619,171980321,254506240,500182858,416792553,535231768,254512236,52693436,45982034,63626560,52693436,418543226,868500439]⟩,⟨[fr239,fr311,fr270,fr279,fr246,fr315,fr13,fr242,fr268,fr264,fr34,fr94,fr31,fr313,fr265,fr40],[1,29245924,52693436,946907923,322290738,560075124,778758694,1239027424,3241573568,136514531,171980321,3672172515,303948003,608466649,2859812709,45982034]⟩,⟨[fr239,fr293,fr242,fr40,fr13,fr264,fr294,fr11,fr19,fr34,fr31,fr251,fr2,fr9,fr10,fr270],[1,(-381760859),254509238,45982034,2155121015,319184551,(-127254619),212941030,1531245443,171980321,121224923,765622222,244624867,29245924,535231768,52693436]⟩,⟨[fr239,fr270,fr313,fr94,fr40,fr10,fr264,fr314,fr13,fr242,fr315,fr279,fr11,fr9,fr34,fr295],[48,2529284928,38542441710,70005919283,2207137632,25691106876,12004385594,3493933933,27621189069,71952,8994,15058472466,10221151452,1403804352,8255055408,6108173744]⟩,⟨[fr239,fr34,fr270,fr297,fr31,fr9,fr313,fr268,fr13,fr11,fr94,fr10,fr40,fr242,fr264,fr279],[1,171980321,52693436,127254619,291159787,29245924,802967723,254506240,793810436,212941030,1531245443,535231768,45982034,254512236,250091429,313717989]⟩,⟨[fr239,fr40,fr313,fr311,fr315,fr265,fr268,fr270,fr264,fr246,fr279,fr94,fr34,fr31,fr242,fr13],[1,45982034,608466649,29245924,560075124,2859812709,3241573568,52693436,136514531,322290738,946907923,3672172515,171980321,303948003,1239027424,778758694]⟩,⟨[fr239,fr242,fr19,fr294,fr313,fr13,fr264,fr270,fr40,fr11,fr9,fr293,fr10,fr34,fr251,fr17],[1,254509238,1531245443,(-127254619),489249734,1421246414,563809418,52693436,45982034,212941030,29245924,(-381760859),535231768,171980321,1254871956,612649678]⟩,⟨[fr239,fr295,fr13,fr264,fr11,fr242,fr9,fr34,fr40,fr10,fr94,fr279,fr313,fr315,fr314,fr270],[48,6108173744,27621189069,12004385594,10221151452,71952,1403804352,8255055408,2207137632,25691106876,70005919283,15058472466,38542441710,8994,3493933933,2529284928]⟩,⟨[fr239,fr9,fr279,fr19,fr11,fr13,fr242,fr264,fr270,fr297,fr17,fr40,fr268,fr10,fr313,fr34],[1,29245924,313717989,1531245443,212941030,793810436,254512236,250091429,52693436,127254619,1240085656,45982034,254506240,535231768,802967723,171980321]⟩,⟨[fr318,fr9,fr8,fr10,fr3,fr40,fr6,fr34,fr319,fr246,fr5,fr320,fr13,fr4,fr14,fr321],[1,29600000,595061250,200308100,64365900,78389000,473142150,157659500,41393300,438837400,38252500,(-3000),913194100,(-186694000),517420400,248362800]⟩]
private theorem frk12:FQ.allOk 15 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr318,fr10,fr137,fr320,fr337,fr246,fr19,fr126,fr125,fr14,fr9,fr328,fr352,fr31,fr353,fr325],[3,639176800,472978500,(-4125),745088400,1278259700,465027900,2603685900,2450330000,1552261200,88800000,193097700,3242862700,76505000,689821425,124179900]⟩,⟨[fr318,fr81,fr46,fr325,fr328,fr353,fr7,fr51,fr125,fr9,fr246,fr14,fr32,fr337,fr43,fr320],[1,867895300,155009300,41393300,64365900,229940475,433947650,639176800,1824021700,29600000,639145500,517420400,276288150,248362800,1106455900,(-1375)]⟩,⟨[fr318,fr325,fr7,fr134,fr328,fr125,fr51,fr32,fr337,fr246,fr320,fr14,fr121,fr9,fr359,fr43],[1,41393300,433947650,712886000,64365900,1824021700,483577000,276288150,248362800,639145500,229939100,517420400,25933300,29600000,893828600,212627300]⟩,⟨[fr318,fr43,fr9,fr328,fr325,fr337,fr24,fr14,fr247,fr353,fr125,fr246,fr134,fr320,fr34,fr360],[1,1106455900,29600000,64365900,41393300,248362800,867895300,517420400,639176800,229940475,316949600,639145500,1352062800,(-1375),157659500,1507072100]⟩,⟨[fr318,fr129,fr246,fr19,fr7,fr325,fr320,fr49,fr32,fr9,fr14,fr352,fr125,fr328,fr353,fr337],[1,639176800,639145500,155009300,433947650,41393300,(-1375),400616200,276288150,29600000,517420400,1507072100,1669012400,64365900,229940475,248362800]⟩,⟨[fr318,fr19,fr32,fr353,fr14,fr7,fr337,fr325,fr328,fr9,fr320,fr31,fr12,fr340,fr11,fr10],[1,269399850,276288150,229940475,517420400,433947650,248362800,41393300,64365900,29600000,(-1375),1106455900,1459522350,1621431350,114390550,753536050]⟩,⟨[fr318,fr328,fr360,fr141,fr363,fr325,fr364,fr13,fr246,fr353,fr34,fr14,fr337,fr320,fr9,fr126],[1,64365900,867895300,(-322227200),1106455900,41393300,639176800,712886000,639145500,229940475,157659500,517420400,248362800,(-1375),29600000,867895300]⟩,⟨[fr318,fr321,fr10,fr24,fr34,fr246,fr9,fr81,fr320,fr319,fr328,fr31,fr13,fr353,fr14,fr19],[3,745088400,639176800,2603685900,472978500,1278259700,88800000,3242862700,(-496732725),124179900,193097700,3319367700,2450330000,689821425,1552261200,2915357900]⟩,⟨[fr318,fr320,fr9,fr246,fr81,fr337,fr328,fr34,fr14,fr31,fr19,fr24,fr13,fr366,fr10,fr367],[3,(-441465750),88800000,1278259700,3242862700,745088400,193097700,472978500,1552261200,3319367700,2915357900,2603685900,2450330000,124179900,639176800,689821425]⟩,⟨[fr453,fr6,fr17,fr22,fr14,fr3,fr34,fr319,fr321,fr148,fr11,fr40,fr454,fr13,fr9,fr51],[1,904347100,99267100,30281700,27939306,10535200,44542068,44568096,270492500,558256100,241503200,874065400,3083924,1124405100,182850500,559830500]⟩]
private theorem frk13:FQ.allOk 15 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr0,fr5,fr15,fr12,fr16,fr17,fr18,fr14,fr19,fr20,fr21,fr22,fr23,fr24,fr25,fr26],[9,14809850700,261800100,15375325900,85283900,1749405800,191814300,217659600,2276726500,(-2327564350),408424500,3556053700,163072000,5061180700,(-488310850),589491500]⟩,⟨[fr0,fr25,fr36,fr5,fr14,fr20,fr9,fr15,fr37,fr18,fr12,fr34,fr21,fr38,fr31,fr39],[3,(-98332600),67143330,3892877500,72553200,(-711417100),17073970,87266700,328556650,63938100,3002977630,511703400,136141500,32855665,425679645,657113300]⟩,⟨[fr0,fr34,fr5,fr40,fr20,fr18,fr21,fr41,fr42,fr6,fr43,fr15,fr25,fr19,fr14,fr44],[31,5287601800,8477949500,763105900,(-9482687350),660693700,1406795500,427724050,624611100,10566809100,25208457650,901755900,(-3147480850),18816500800,749716400,33593312900]⟩,⟨[fr0,fr5,fr36,fr25,fr15,fr14,fr70,fr20,fr49,fr71,fr7,fr12,fr18,fr47,fr32,fr21],[3,4234356900,937915800,(-45726950),87266700,72553200,315633900,(-658811450),1075903300,413926500,985669950,3899595600,63938100,27595100,473966550,136141500]⟩,⟨[fr0,fr5,fr26,fr14,fr18,fr25,fr22,fr21,fr31,fr19,fr75,fr23,fr12,fr24,fr28,fr76],[3,4083777900,18822375,72553200,63938100,(-305278600),616791900,136141500,447378525,2109237250,87266700,18822375,4769759050,2227191600,21320975,(-633714950)]⟩,⟨[fr0,fr25,fr77,fr28,fr78,fr21,fr23,fr18,fr14,fr22,fr26,fr24,fr31,fr5,fr12,fr19],[3,(-589926750),87266700,21320975,633714950,136141500,18822375,63938100,72553200,616791900,18822375,2227191600,447378525,4083777900,4769759050,2109237250]⟩,⟨[fr83,fr51,fr21,fr13,fr14,fr84,fr31,fr18,fr34,fr24,fr11,fr25,fr9,fr85,fr19,fr86,fr10],[1,859541600,45380500,2273261700,24184400,29088900,1516659600,21312700,170567800,657113300,2900,(-369899550),27595100,657116200,1835666400,806972250,2900]⟩,⟨[fr83,fr11,fr25,fr10,fr31,fr85,fr9,fr13,fr7,fr19,fr77,fr80,fr91,fr2,fr14,fr86,fr21],[1,255240300,(-922999750),161410900,1422830200,912353600,27595100,681097000,170567800,498739100,29088900,315977700,93829400,21312700,24184400,1317447050,45380500]⟩,⟨[fr83,fr97,fr98,fr24,fr11,fr18,fr86,fr13,fr99,fr25,fr34,fr19,fr9,fr14,fr31,fr3,fr10],[3,2830890200,87266700,1971339900,859550300,63938100,1309109750,5352967300,214885400,(-302003850),511703400,2068832800,82785300,72553200,4549978800,136141500,859550300]⟩,⟨[fr83,fr21,fr25,fr19,fr18,fr97,fr7,fr13,fr10,fr100,fr80,fr101,fr11,fr99,fr98,fr9,fr31],[3,136141500,(-165862350),1120899700,63938100,1449227250,511703400,4405034200,859550300,1381662950,947933100,72553200,859550300,214885400,87266700,82785300,3168315850]⟩,⟨[fr83,fr123,fr118,fr101,fr121,fr125,fr22,fr25,fr43,fr9,fr34,fr126,fr127,fr13,fr124,fr128],[3,187658800,87266700,72553200,429775150,5507034000,2401115050,(-150),4549978800,82785300,511703400,1971339900,136141500,3284134500,904661250,63938100]⟩,⟨[fr83,fr129,fr126,fr123,fr14,fr118,fr124,fr125,fr25,fr128,fr130,fr13,fr8,fr9,fr49,fr34],[1,859550300,657113300,(-510480600),24184400,29088900,507260150,1835678000,(-50),21312700,45380500,1954261800,1516663600,27595100,4000,170567800]⟩,⟨[fr83,fr134,fr11,fr31,fr10,fr9,fr127,fr8,fr34,fr124,fr125,fr25,fr126,fr123,fr118,fr101,fr128],[3,3284134500,859550300,1719088600,859550300,82785300,136141500,2830890200,511703400,904661250,2068832800,(-150),1971339900,187658800,87266700,72553200,63938100]⟩,⟨[fr83,fr34,fr31,fr118,fr70,fr126,fr25,fr124,fr125,fr13,fr10,fr107,fr9,fr127,fr128,fr101,fr11],[3,511703400,1719088600,87266700,2830890200,1971339900,(-150),904661250,2068832800,3284134500,765720900,93829400,82785300,136141500,63938100,72553200,765720900]⟩,⟨[fr83,fr135,fr107,fr101,fr9,fr127,fr125,fr124,fr136,fr31,fr118,fr13,fr25,fr137,fr128,fr138],[3,2669479300,349069700,72553200,82785300,136141500,4110755200,904661250,1531441800,4549978800,87266700,963724900,(-150),511703400,63938100,2320409600]⟩,⟨[fr83,fr128,fr118,fr13,fr34,fr141,fr25,fr127,fr70,fr10,fr101,fr31,fr11,fr9,fr107,fr126,fr124],[3,63938100,87266700,3284134500,511703400,2068832800,(-150),136141500,2830890200,765720900,72553200,1719088600,765720900,82785300,93829400,1971339900,904661250]⟩,⟨[fr83,fr101,fr21,fr7,fr168,fr31,fr125,fr124,fr2,fr32,fr25,fr10,fr172,fr11,fr9,fr169,fr13],[3,72553200,136141500,985669950,87266700,1719088600,2068832800,1449227250,63938100,473966550,1892495450,859550300,2830890200,859550300,82785300,46914700,3284134500]⟩,⟨[fr83,fr183,fr12,fr18,fr14,fr7,fr43,fr177,fr184,fr32,fr185,fr15,fr13,fr124,fr25,fr3],[1,33739500,927733200,21312700,24184400,328556650,1449180600,(-127620150),27595100,157988850,690852800,29088900,1094711500,642218150,35478250,45380500]⟩,⟨[fr83,fr206,fr18,fr166,fr9,fr7,fr227,fr228,fr32,fr31,fr21,fr211,fr25,fr125,fr183,fr13],[1,127620150,21312700,29088900,27595100,328556650,1170715990,(-24184400),157988850,343816120,45380500,829023360,1112882930,1835678000,171910060,1094711500]⟩,⟨[fr322,fr5,fr246,fr22,fr6,fr320,fr26,fr17,fr323,fr324,fr19,fr325,fr326,fr327,fr12,fr14,fr328],[9,11569781200,5752309500,3136239600,3511380100,(-415434050),2235265200,5704777200,581719000,187570250,6379331750,372539700,(-2484885950),78829750,20125459050,4656783600,579293100]⟩,⟨[fr322,fr326,fr336,fr328,fr26,fr337,fr246,fr325,fr32,fr19,fr17,fr323,fr7,fr12,fr320,fr5,fr14],[1,(-294827550),14800000,64365900,248362800,285947650,639145500,41393300,276288150,796714000,178616200,158052350,433947650,1394836500,(-64888450),1211072100,517420400]⟩,⟨[fr322,fr129,fr22,fr14,fr325,fr12,fr320,fr19,fr26,fr338,fr17,fr339,fr24,fr34,fr326,fr246,fr328],[1,13959176800,12163072100,517420400,41393300,34149515500,(-2432888450),35973537200,248362800,14800000,151544100,1184000000,867895300,157659500,(-2662827550),639145500,64365900]⟩,⟨[fr322,fr36,fr125,fr340,fr338,fr326,fr325,fr26,fr246,fr32,fr328,fr19,fr14,fr5,fr7,fr320,fr341],[1,709383800,401268200,571895300,14800000,(-294827550),41393300,248362800,639145500,276288150,64365900,67225500,517420400,323072100,433947650,(-64888450),1184000000]⟩,⟨[fr322,fr43,fr340,fr325,fr338,fr341,fr125,fr19,fr22,fr326,fr7,fr26,fr328,fr246,fr14,fr32,fr320],[1,1032455900,248823200,41393300,14800000,1184000000,1370484500,453537200,323072100,(-294827550),433947650,248362800,64365900,639145500,517420400,276288150,(-64888450)]⟩,⟨[fr322,fr326,fr43,fr320,fr141,fr34,fr246,fr126,fr338,fr325,fr148,fr14,fr346,fr13,fr26,fr328,fr347],[1,(-294827550),1032455900,(-64888450),1824021700,157659500,639145500,867895300,14800000,41393300,248823200,517420400,2691072100,730462800,248362800,64365900,1184000000]⟩,⟨[fr322,fr343,fr326,fr32,fr320,fr36,fr7,fr8,fr14,fr325,fr49,fr26,fr12,fr246,fr338,fr5,fr328],[27,236800000,(-6776343850),7459780050,(-567988150),16183278000,11716586550,15441173100,13970350800,1117619100,31957915400,6705795600,24538239300,17256928500,44400000,28801773600,1737879300]⟩,⟨[fr322,fr343,fr348,fr6,fr320,fr40,fr26,fr328,fr22,fr13,fr34,fr8,fr247,fr326,fr14,fr325,fr246],[3,29600000,444000000,2514032550,(-46665350),3756379200,745088400,193097700,1349848600,1303388400,472978500,657335150,3693530400,(-736482650),1552261200,124179900,1917436500]⟩,⟨[fr322,fr6,fr26,fr339,fr40,fr246,fr34,fr17,fr36,fr328,fr325,fr341,fr5,fr320,fr326,fr14,fr349],[31,17495590800,7699246800,116581750,8086427300,19813510500,4887444500,4298068950,15830567500,1995342900,1283192300,31999418250,2861461800,(-2244705450),(-9372817550),16040032400,458800000]⟩,⟨[fr322,fr6,fr17,fr40,fr14,fr36,fr349,fr326,fr5,fr26,fr34,fr341,fr328,fr246,fr343,fr325,fr320],[27,15441173100,1801077025,7449173100,13970350800,10222768500,364625475,(-7843762100),4071735600,6705795600,4256806500,25174038000,1737879300,17256928500,23316350,1117619100,(-1635406400)]⟩,⟨[fr322,fr246,fr28,fr12,fr24,fr22,fr5,fr337,fr328,fr14,fr320,fr19,fr326,fr350,fr324,fr319,fr17],[6,3834873000,39414875,9629468650,5680350300,2605057800,6912217800,59355375,386195400,3104522400,(-1007647400),6749163250,(-1393824800),1490176800,59355375,248359800,332837775]⟩,⟨[fr322,fr246,fr12,fr328,fr351,fr26,fr14,fr28,fr17,fr22,fr324,fr5,fr320,fr337,fr319,fr24,fr19],[6,3834873000,9629468650,386195400,1393824800,1490176800,3104522400,39414875,332837775,2605057800,59355375,6912217800,(-911295400),59355375,248359800,5680350300,6749163250]⟩,⟨[fr322,fr19,fr352,fr9,fr353,fr354,fr327,fr125,fr24,fr246,fr14,fr328,fr136,fr26,fr36,fr325,fr320],[9,1218782050,6234462700,187570250,2069464275,394148750,78829750,11867921600,7022760200,5752309500,4656783600,579293100,10482376200,2235265200,3329491650,372539700,(-12375)]⟩]
private theorem frk14:FQ.allOk 16 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr322,fr13,fr7,fr14,fr246,fr337,fr328,fr36,fr32,fr9,fr320,fr26,fr353,fr365,fr323,fr325,fr10],[1,850444150,433947650,517420400,459754050,523643375,64365900,1106455900,276288150,29600000,(-1375),248362800,229940475,1148289200,624645825,41393300,179391450]⟩,⟨[fr322,fr36,fr9,fr353,fr40,fr34,fr14,fr26,fr328,fr17,fr323,fr320,fr13,fr246,fr365,fr325,fr348],[1,1390074050,29600000,229940475,433947650,157659500,517420400,248362800,64365900,283618150,1073124450,(-1375),595887950,639145500,1507072100,41393300,433947650]⟩,⟨[fr322,fr14,fr246,fr348,fr13,fr328,fr40,fr320,fr325,fr323,fr26,fr365,fr9,fr34,fr353,fr17,fr36],[1,517420400,639145500,433947650,595887950,64365900,433947650,(-1375),41393300,1073124450,248362800,1507072100,29600000,157659500,229940475,283618150,1390074050]⟩,⟨[fr322,fr40,fr9,fr17,fr26,fr13,fr353,fr246,fr36,fr325,fr323,fr320,fr14,fr365,fr328,fr348,fr34],[1,433947650,29600000,283618150,248362800,595887950,229940475,639145500,1390074050,41393300,1073124450,(-1375),517420400,1507072100,64365900,433947650,157659500]⟩,⟨[fr322,fr349,fr14,fr320,fr26,fr34,fr353,fr10,fr365,fr31,fr246,fr24,fr325,fr12,fr19,fr337,fr328],[1,14800000,517420400,(-148001375),248362800,157659500,377940475,547649780,1595772540,1032455900,91495720,867895300,41393300,731414180,364836760,559772540,64365900]⟩,⟨[fr368,fr14,fr26,fr51,fr246,fr24,fr321,fr328,fr320,fr34,fr366,fr10,fr17,fr369,fr13,fr9,fr19],[1,517420400,248362800,483577000,587278900,867895300,961160750,64365900,(-648435050),157659500,41393300,51866600,1507070100,919761900,1461546000,29600000,1616555300]⟩,⟨[fr368,fr34,fr10,fr321,fr9,fr319,fr246,fr24,fr369,fr17,fr320,fr372,fr26,fr14,fr94,fr328,fr13],[3,472978500,639176800,3850636250,88800000,124179900,1278259700,2603685900,3242862700,1605852400,(-2912459150),120894250,745088400,1552261200,2915357900,193097700,2450330000]⟩,⟨[fr368,fr374,fr375,fr80,fr246,fr14,fr19,fr319,fr7,fr10,fr26,fr3,fr17,fr320,fr9,fr321,fr13],[3,3242862700,(-120894250),1657728900,1278259700,1552261200,1257629000,124179900,472978500,639176800,745088400,193097700,4521210300,(-104482650),88800000,607773550,4035463800]⟩,⟨[fr368,fr320,fr26,fr393,fr138,fr22,fr394,fr9,fr8,fr246,fr94,fr10,fr395,fr396,fr397,fr7,fr13],[1,(-50),248362800,483577000,34499650,775777050,64365900,29600000,109485200,587278900,1616555300,51866600,360942650,517420400,41393300,157659500,2346808250]⟩,⟨[fr368,fr417,fr328,fr10,fr17,fr429,fr126,fr381,fr94,fr395,fr246,fr14,fr426,fr320,fr9,fr26,fr13],[3,(-120894250),193097700,639176800,4848715100,472978500,1657728900,124179900,2915357900,2635089150,1278259700,1552261200,3242862700,2472075400,88800000,745088400,5693192700]⟩,⟨[fr368,fr417,fr246,fr24,fr426,fr19,fr13,fr10,fr14,fr49,fr320,fr381,fr9,fr137,fr26,fr395,fr328],[3,(-120894250),1278259700,2603685900,3242862700,2915357900,5693192700,639176800,1552261200,7764073000,2472075400,124179900,88800000,472978500,745088400,2635089150,193097700]⟩,⟨[fr368,fr432,fr9,fr17,fr246,fr137,fr26,fr19,fr10,fr417,fr24,fr13,fr14,fr395,fr328,fr381,fr320],[3,3242862700,88800000,7764073000,1278259700,472978500,745088400,2915357900,639176800,(-120894250),2603685900,5693192700,1552261200,2635089150,193097700,124179900,2472075400]⟩,⟨[fr368,fr432,fr320,fr19,fr32,fr9,fr26,fr10,fr395,fr381,fr328,fr17,fr14,fr13,fr246,fr7,fr417],[3,3242862700,2472075400,2915357900,828864450,88800000,745088400,639176800,2635089150,124179900,193097700,7764073000,1552261200,5693192700,1278259700,1301842950,(-120894250)]⟩,⟨[fr458,fr393,fr352,fr137,fr21,fr15,fr125,fr14,fr81,fr456,fr459,fr9,fr13,fr460,fr24,fr26,fr11],[1,559830500,805080000,182850500,44542068,44568096,1808694200,558256100,129548800,307548,233657200,27939306,189776300,10535200,374798300,270492500,241503200]⟩,⟨[fr458,fr14,fr456,fr81,fr51,fr21,fr11,fr459,fr13,fr125,fr26,fr352,fr32,fr15,fr7,fr460,fr9],[1,558256100,307548,129548800,559830500,44542068,241503200,233657200,189776300,1808694200,270492500,805080000,284463900,44568096,467314400,10535200,27939306]⟩,⟨[fr458,fr26,fr459,fr460,fr21,fr13,fr456,fr9,fr364,fr15,fr360,fr11,fr34,fr363,fr141,fr14,fr126],[1,270492500,233657200,10535200,44542068,1124405100,307548,27939306,559830500,44568096,934628800,241503200,182850500,805080000,(-245595600),558256100,934628800]⟩,⟨[fr458,fr11,fr157,fr86,fr459,fr31,fr19,fr10,fr24,fr9,fr34,fr14,fr456,fr18,fr21,fr13,fr81],[3,1284340100,133704288,811477500,700971600,2415240000,3186760600,559830500,2803886400,83817918,548551500,1674768300,513385968,31605600,133626204,3196259000,3363716900]⟩,⟨[fr458,fr462,fr19,fr13,fr14,fr456,fr34,fr21,fr31,fr463,fr10,fr18,fr26,fr24,fr81,fr11,fr9],[3,700971600,3186760600,3196259000,1674768300,402880068,548551500,133626204,2415240000,133704288,559830500,31605600,811477500,2803886400,3363716900,1284340100,83817918]⟩,⟨[fr477,fr454,fr13,fr478,fr397,fr395,fr14,fr479,fr138,fr22,fr11,fr125,fr393,fr26,fr480,fr476,fr8],[1,9995,1119856450,44542068,44568096,141860945,27939306,182850500,4548650,125000150,241503200,1808694200,559830500,270492500,10535200,558256100,805080000]⟩]
private theorem frk15:FQ.allOk 16 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr0,fr20,fr27,fr24,fr21,fr28,fr25,fr15,fr29,fr30,fr31,fr14,fr8,fr32,fr12,fr18,fr19],[3,(-1717400675),4234356900,2302481100,136141500,27595100,(-1104316175),87266700,4234356900,4234356900,4234344900,72553200,315633900,150579000,1376134900,63938100,6883168900]⟩,⟨[fr0,fr22,fr21,fr25,fr5,fr29,fr14,fr15,fr17,fr19,fr12,fr7,fr30,fr32,fr20,fr33,fr18],[1,105211300,45380500,(-61234150),1687403300,137975500,24184400,29088900,239731450,36687600,1299865200,328556650,137975500,157988850,(-265595650),13797550,21312700]⟩,⟨[fr0,fr34,fr29,fr25,fr15,fr12,fr6,fr5,fr14,fr35,fr20,fr19,fr31,fr18,fr30,fr8,fr21],[1,170567800,413926500,(-61234150),29088900,25321500,328556650,583599300,24184400,13797550,(-265595650),36687600,206959250,21312700,413926500,328556650,45380500]⟩,⟨[fr0,fr34,fr5,fr40,fr41,fr6,fr15,fr25,fr14,fr21,fr47,fr29,fr43,fr30,fr20,fr18,fr44],[3,511703400,1610030100,315633900,26243268,1143486900,87266700,(-133204510),72553200,136141500,10099588,263308740,1614747520,263308740,(-746289010),63938100,1684658880]⟩,⟨[fr0,fr20,fr36,fr41,fr15,fr13,fr32,fr48,fr49,fr25,fr29,fr18,fr21,fr14,fr50,fr7,fr8],[1,(-265595650),1835678000,13797550,29088900,3210442700,157988850,15848650,3024322400,(-61234150),1135501300,21312700,45380500,24184400,1135501300,328556650,2636316250]⟩,⟨[fr0,fr51,fr41,fr20,fr36,fr13,fr25,fr21,fr14,fr49,fr30,fr15,fr32,fr52,fr18,fr53,fr7],[1,31697300,13797550,(-257671325),1835678000,589975100,(-53309825),45380500,24184400,388006150,1294385150,29088900,157988850,1103804000,21312700,1294385150,328556650]⟩,⟨[fr0,fr53,fr31,fr72,fr13,fr32,fr36,fr25,fr21,fr30,fr14,fr7,fr18,fr5,fr15,fr20],[1,328556650,540531900,27595100,554175600,157988850,116577400,76741350,45380500,328556650,24184400,328556650,21312700,859550300,29088900,(-127620150)]⟩,⟨[fr0,fr6,fr19,fr20,fr43,fr5,fr18,fr21,fr44,fr30,fr15,fr29,fr25,fr73,fr34,fr14,fr40],[1,381162300,458056800,(-265595650),758861250,307648300,21312700,45380500,406483800,559344700,29088900,559344700,(-61234150),13797550,170567800,24184400,105211300]⟩,⟨[fr0,fr14,fr48,fr20,fr73,fr21,fr36,fr29,fr8,fr49,fr7,fr13,fr25,fr32,fr50,fr15,fr18],[1,24184400,153824150,(-265595650),13797550,45380500,1835678000,1273476800,2774291750,3162297900,328556650,3210442700,(-61234150),157988850,1273476800,29088900,21312700]⟩,⟨[fr0,fr5,fr7,fr49,fr25,fr52,fr30,fr18,fr73,fr12,fr20,fr14,fr32,fr21,fr15,fr36,fr53],[1,307648300,328556650,105679350,(-61234150),965828500,1156409650,21312700,13797550,25321500,(-265595650),24184400,157988850,45380500,29088900,1245702900,1156409650]⟩,⟨[fr0,fr12,fr18,fr21,fr32,fr25,fr29,fr36,fr73,fr74,fr15,fr70,fr7,fr14,fr20,fr49,fr30],[2,242028130,42625400,90761000,315977700,(-276292450),3008426050,3913384130,42977515,30764830,58177800,454676300,657113300,48368800,(-685015450),1549628805,3008426050]⟩,⟨[fr0,fr32,fr20,fr36,fr30,fr72,fr14,fr25,fr53,fr15,fr5,fr13,fr7,fr31,fr18,fr21],[1,157988850,(-127620150),116577400,328556650,27595100,24184400,76741350,328556650,29088900,859550300,554175600,328556650,540531900,21312700,45380500]⟩,⟨[fr87,fr12,fr31,fr88,fr34,fr14,fr84,fr89,fr13,fr25,fr11,fr21,fr9,fr24,fr26,fr18,fr10,fr90],[1,65293120,1516659600,566178040,170567800,24184400,29088900,625095930,528533460,(-188023230),475242780,45380500,27595100,657113300,566178040,21312700,475242780,22734540]⟩,⟨[fr87,fr2,fr31,fr9,fr11,fr10,fr14,fr7,fr88,fr77,fr21,fr12,fr26,fr89,fr39,fr20,fr25,fr13],[1,21312700,1516659600,27595100,475242780,475242780,24184400,170567800,566178040,29088900,45380500,170619020,460852140,625095930,105325900,110001240,(-120647390),528533460]⟩,⟨[fr87,fr13,fr11,fr92,fr10,fr77,fr93,fr24,fr94,fr25,fr95,fr31,fr34,fr21,fr23,fr96,fr39,fr18],[1,347551700,365620700,429277850,365620700,29088900,912353600,574328000,345600100,(-397298600),93829400,1834664600,170567800,45380500,27595100,24184400,27595100,21312700]⟩,⟨[fr87,fr24,fr89,fr93,fr26,fr19,fr15,fr21,fr102,fr31,fr23,fr13,fr34,fr25,fr14,fr18,fr95],[1,657113300,39472750,546732900,27595100,1835678000,29088900,45380500,182810350,1489064500,27595100,2934491700,170567800,(-749163000),24184400,21312700,1190691500]⟩,⟨[fr87,fr77,fr18,fr93,fr89,fr13,fr25,fr26,fr23,fr31,fr34,fr21,fr103,fr24,fr95,fr14,fr19],[1,29088900,21312700,546732900,39472750,2934491700,(-882072500),27595100,27595100,1489064500,170567800,45380500,182810350,657113300,1190691500,24184400,1835678000]⟩,⟨[fr83,fr110,fr86,fr24,fr14,fr31,fr34,fr111,fr10,fr112,fr9,fr107,fr13,fr113,fr11,fr19,fr105,fr25],[3,1215365500,4139999950,1971339900,72553200,4549978800,511703400,63938100,765720900,136141500,82785300,93829400,2522077100,1415445100,765720900,2068832800,87266700,(-2224283250)]⟩,⟨[fr83,fr113,fr116,fr25,fr111,fr13,fr14,fr9,fr31,fr10,fr115,fr19,fr107,fr34,fr86,fr11,fr24,fr117],[3,1415445100,136141500,(-1755926150),63938100,2522077100,72553200,82785300,4549978800,765720900,87266700,2068832800,93829400,511703400,4139999950,765720900,1971339900,1351507000]⟩,⟨[fr83,fr120,fr14,fr10,fr9,fr118,fr24,fr86,fr113,fr11,fr107,fr111,fr19,fr31,fr25,fr112,fr13,fr34],[3,1215365500,72553200,765720900,82785300,87266700,1971339900,4139999950,1415445100,765720900,93829400,63938100,2068832800,4549978800,(-1015286050),136141500,2522077100,511703400]⟩,⟨[fr83,fr11,fr122,fr9,fr112,fr25,fr13,fr111,fr24,fr123,fr10,fr101,fr34,fr31,fr19,fr113,fr118,fr124],[3,859550300,1215365500,82785300,136141500,(-1015286050),2522077100,63938100,1971339900,187658800,859550300,72553200,511703400,4549978800,2068832800,1415445100,87266700,648908850]⟩,⟨[fr83,fr11,fr80,fr25,fr113,fr107,fr19,fr7,fr9,fr143,fr111,fr13,fr31,fr101,fr8,fr10,fr144,fr112],[3,765720900,947933100,(-198212100),461879700,93829400,1120899700,511703400,82785300,398291550,63938100,3481274800,2642848000,72553200,1907130800,765720900,87266700,136141500]⟩,⟨[fr87,fr10,fr31,fr11,fr153,fr25,fr12,fr76,fr18,fr24,fr3,fr154,fr89,fr9,fr34,fr155,fr14,fr26],[1,651420600,1516659600,651420600,440444550,(-100667950),770004400,198090150,21312700,657113300,45380500,(-654266950),801273750,27595100,170567800,29088900,24184400,654266950]⟩,⟨[fr87,fr156,fr31,fr25,fr11,fr14,fr157,fr13,fr9,fr89,fr21,fr10,fr137,fr12,fr154,fr18,fr39,fr158],[3,1041420820,3508557980,(-97658730),2467149160,72553200,87266700,544179560,82785300,1875287790,136141500,384307520,511703400,852992660,(-1698534120),63938100,657113300,330003720]⟩,⟨[fr87,fr31,fr13,fr154,fr156,fr26,fr89,fr11,fr14,fr7,fr32,fr18,fr158,fr12,fr157,fr9,fr21,fr25],[1,1041416820,53290680,(-566178040),475242780,90935260,625095930,950485560,24184400,328556650,157988850,21312700,110001240,65293120,29088900,27595100,45380500,(-32552910)]⟩,⟨[fr87,fr89,fr18,fr12,fr7,fr14,fr3,fr166,fr154,fr39,fr9,fr25,fr10,fr26,fr13,fr11,fr167,fr31],[1,625095930,21312700,170619020,170567800,24184400,45380500,29088900,(-566178040),105325900,27595100,(-55198870),475242780,460852140,528533460,475242780,110001240,1516659600]⟩,⟨[fr87,fr39,fr89,fr13,fr154,fr31,fr10,fr2,fr12,fr14,fr9,fr21,fr25,fr168,fr137,fr156,fr169,fr11],[3,657113300,1875287790,544179560,(-1698534120),3508557980,384307520,63938100,852992660,72553200,82785300,136141500,(-89127690),87266700,511703400,1041420820,330003720,2467149160]⟩,⟨[fr87,fr11,fr168,fr89,fr43,fr14,fr2,fr9,fr13,fr10,fr24,fr21,fr34,fr154,fr26,fr169,fr25,fr12],[1,475242780,29088900,625095930,1516659600,24184400,21312700,27595100,528533460,475242780,657113300,45380500,170567800,(-566178040),566178040,110001240,(-29709230),65293120]⟩,⟨[fr87,fr169,fr13,fr9,fr168,fr25,fr89,fr31,fr154,fr173,fr11,fr96,fr141,fr2,fr34,fr126,fr10,fr21],[1,110001240,528533460,27595100,29088900,(-29709230),649280330,1516659600,(-566178040),(-566178040),475242780,24184400,(-65293120),21312700,170567800,657113300,475242780,45380500]⟩,⟨[fr87,fr168,fr13,fr169,fr154,fr174,fr14,fr89,fr9,fr21,fr31,fr24,fr10,fr25,fr34,fr175,fr2,fr11],[1,29088900,9151790300,959268300,(-2830890200),4028539400,24184400,5154520250,27595100,45380500,19264058200,657113300,2173776900,(-312798250),170567800,2830890200,21312700,2173776900]⟩,⟨[fr87,fr10,fr89,fr31,fr176,fr9,fr12,fr32,fr168,fr25,fr14,fr169,fr11,fr21,fr94,fr7,fr154,fr2],[1,2173776900,5154520250,3252838300,2830890200,27595100,11426498500,157988850,29088900,(-312798250),24184400,959268300,2173776900,45380500,4567068900,328556650,(-2830890200),21312700]⟩,⟨[fr87,fr25,fr154,fr12,fr21,fr32,fr9,fr7,fr11,fr176,fr89,fr31,fr168,fr14,fr94,fr10,fr2,fr169],[1,(-312798250),(-2830890200),11426498500,45380500,157988850,27595100,328556650,2173776900,2830890200,5154520250,3252838300,29088900,24184400,4567068900,2173776900,21312700,959268300]⟩]
private theorem frk16:FQ.allOk 17 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr87,fr23,fr16,fr25,fr177,fr3,fr39,fr9,fr178,fr179,fr18,fr125,fr14,fr26,fr31,fr154,fr15],[1107,7893595950,10489919700,(-41183169850),(-261961894950),50236213500,207508408700,12164260050,639555446050,1354596232850,23593158900,1824587137300,26772130800,95860608400,979043536700,1675640515500,32201412300]⟩,⟨[fr87,fr180,fr177,fr94,fr154,fr18,fr12,fr14,fr3,fr25,fr32,fr181,fr182,fr31,fr15,fr7,fr179],[1,3690440500,(-2301397050),7175601180,5864217400,21312700,5339923180,24184400,45380500,(-1413706350),157988850,407160280,217377690,12382701280,29088900,328556650,12235694950]⟩,⟨[fr87,fr179,fr18,fr14,fr7,fr46,fr125,fr177,fr15,fr3,fr182,fr25,fr186,fr49,fr154,fr32,fr26],[3,4134262450,63938100,72553200,985669950,1731937700,2578918100,(-796786950),87266700,136141500,41392650,(-169516250),2928115900,1306253000,1306241000,473966550,2035801400]⟩,⟨[fr87,fr179,fr26,fr177,fr7,fr18,fr125,fr3,fr32,fr31,fr178,fr15,fr14,fr184,fr134,fr154,fr25],[1,642218150,328556650,(-127620150),328556650,21312700,1835678000,45380500,157988850,1120623950,396035650,29088900,24184400,27595100,766154850,859550300,35478250]⟩,⟨[fr87,fr14,fr154,fr126,fr184,fr25,fr31,fr13,fr179,fr177,fr141,fr15,fr18,fr173,fr34,fr185,fr3],[1,24184400,67479000,657113300,27595100,35478250,1516659600,1162190500,642218150,(-127620150),(-1332607200),29088900,21312700,67479000,170567800,792071300,45380500]⟩,⟨[fr87,fr32,fr179,fr25,fr125,fr7,fr177,fr172,fr194,fr31,fr195,fr18,fr14,fr13,fr15,fr3,fr154],[1,157988850,1691612190,257019290,2111629000,328556650,(-265595650),470287060,13797550,868123020,365075760,21312700,24184400,101287900,29088900,45380500,(-137975500)]⟩,⟨[fr87,fr18,fr25,fr17,fr3,fr34,fr24,fr19,fr178,fr14,fr200,fr179,fr154,fr15,fr177,fr176,fr13],[3,63938100,(-445467250),3044525500,136141500,511703400,1971339900,5507034000,3139605400,72553200,82785300,6341870450,8689255800,87266700,(-1210713450),1143486900,212511900]⟩,⟨[fr87,fr176,fr13,fr177,fr17,fr15,fr34,fr179,fr14,fr3,fr24,fr18,fr19,fr178,fr200,fr25,fr154],[3,1143486900,212511900,(-1210713450),3044525500,87266700,511703400,6341870450,72553200,136141500,1971339900,63938100,5507034000,3139605400,82785300,(-445467250),8689255800]⟩,⟨[fr87,fr19,fr75,fr31,fr154,fr103,fr16,fr178,fr18,fr185,fr13,fr179,fr21,fr25,fr96,fr39,fr23],[27,28171130500,785400300,24634831500,40346803400,6982693050,255851700,14546503200,575442900,4082748700,18048244800,35550639250,1225273500,(-4015871600),652978800,5061180700,489216000]⟩,⟨[fr87,fr96,fr7,fr195,fr185,fr21,fr154,fr75,fr179,fr32,fr25,fr18,fr12,fr31,fr182,fr103,fr13],[3,72553200,985669950,446157250,1589644150,136141500,413926500,87266700,4061709250,473966550,(-481094900),63938100,851542600,3657664300,41392650,796786950,303863700]⟩,⟨[fr87,fr32,fr96,fr7,fr103,fr195,fr179,fr194,fr21,fr185,fr154,fr18,fr19,fr75,fr25,fr31,fr13],[3,473966550,72553200,985669950,796786950,860083750,4061709250,41392650,136141500,1175717650,(-413926500),63938100,1632016400,87266700,(-481094900),4485517300,1935880100]⟩,⟨[fr87,fr178,fr96,fr31,fr21,fr18,fr176,fr25,fr195,fr179,fr32,fr12,fr7,fr75,fr200,fr94,fr103],[3,967291450,72553200,2249996600,136141500,63938100,3315800850,(-1170972400),2172313950,6269317250,473966550,4132116000,985669950,87266700,82785300,9639150000,1210713450]⟩,⟨[fr87,fr25,fr31,fr200,fr21,fr96,fr195,fr103,fr178,fr179,fr176,fr18,fr75,fr7,fr12,fr94,fr32],[3,(-1170972400),2249996600,82785300,136141500,72553200,2172313950,1210713450,967291450,6269317250,3315800850,63938100,87266700,985669950,4132116000,9639150000,473966550]⟩,⟨[fr87,fr77,fr18,fr96,fr19,fr179,fr80,fr7,fr178,fr154,fr25,fr31,fr21,fr201,fr12,fr185,fr23],[3,87266700,63938100,72553200,192848100,2737144450,947933100,511703400,561173300,1766305200,(-266532650),3906020200,136141500,548431050,2856824400,1805769300,82785300]⟩,⟨[fr87,fr154,fr34,fr12,fr13,fr202,fr25,fr9,fr166,fr203,fr31,fr204,fr21,fr24,fr10,fr26,fr11,fr18],[1,(-566178040),170567800,65293120,528533460,(-649280330),(-133276900),27595100,29088900,(-24184400),1516659600,110001240,45380500,657113300,475242780,566178040,475242780,21312700]⟩,⟨[fr87,fr18,fr166,fr154,fr31,fr25,fr26,fr3,fr10,fr9,fr24,fr205,fr203,fr34,fr11,fr12,fr202,fr13],[1,21312700,29088900,(-566178040),1516659600,(-68656160),566178040,45380500,475242780,27595100,657113300,110001240,(-24184400),170567800,475242780,65293120,(-649280330),528533460]⟩,⟨[fr87,fr185,fr13,fr154,fr18,fr166,fr25,fr9,fr43,fr39,fr178,fr21,fr16,fr125,fr203,fr202,fr206],[27,5061180700,10424186300,33497779400,575442900,785400300,(-649840850),489216000,27243983500,5061180700,12426567200,1225273500,255851700,24257402500,(-652978800),30332335250,6004261050]⟩,⟨[fr87,fr166,fr206,fr9,fr178,fr16,fr185,fr21,fr13,fr18,fr26,fr96,fr25,fr31,fr207,fr39,fr12],[54,1570800600,12008522100,978432000,6521522625,511703400,77117920200,2450547000,8847649125,1150885800,12000723475,1305957600,(-121323065100),163816584525,90997005750,10122361400,219467430200]⟩,⟨[fr87,fr18,fr154,fr203,fr166,fr31,fr202,fr126,fr206,fr16,fr19,fr21,fr208,fr125,fr25,fr209,fr178],[3,63938100,7545768900,(-72553200),87266700,615284600,7031641850,3100350900,1210713450,82785300,1269057000,136141500,1143486900,4237977000,1271253550,978432000,2377280800]⟩,⟨[fr87,fr126,fr13,fr202,fr25,fr208,fr31,fr21,fr206,fr203,fr125,fr154,fr178,fr210,fr9,fr18,fr166],[3,947933100,3284134500,3168327850,2651008550,1971339900,1719088600,136141500,382860450,(-72553200),5507034000,2578650900,859550300,511703400,82785300,63938100,87266700]⟩,⟨[fr87,fr211,fr126,fr31,fr154,fr21,fr9,fr16,fr13,fr203,fr25,fr18,fr125,fr166,fr195,fr202,fr206],[9,7546494140,5061180700,706395880,426419500,408424500,163072000,85283900,5161789000,(-217659600),9845378570,191814300,16521102000,261800100,2485313440,15141774510,2001420350]⟩,⟨[fr87,fr195,fr203,fr16,fr13,fr178,fr21,fr166,fr202,fr212,fr125,fr9,fr31,fr25,fr206,fr18,fr24],[27,7711792020,(-652978800),255851700,4037699940,3389469520,1225273500,785400300,30332335250,11447667060,49563306000,489216000,20857497140,(-649840850),6004261050,575442900,15183542100]⟩,⟨[fr87,fr26,fr154,fr18,fr32,fr203,fr180,fr43,fr13,fr25,fr182,fr7,fr166,fr125,fr202,fr206,fr21],[3,2035801400,1306241000,63938100,473966550,(-72553200),2928115900,7478094700,4124294100,(-115420150),41392650,985669950,87266700,5507034000,4061709250,796786950,136141500]⟩,⟨[fr87,fr32,fr31,fr166,fr18,fr25,fr19,fr12,fr7,fr182,fr21,fr207,fr26,fr96,fr185,fr206,fr178],[2,315977700,6853490575,58177800,42625400,(-5444190300),797988825,8418251225,657113300,27595100,90761000,4061709250,1000564625,48368800,2822904600,531191300,241537875]⟩,⟨[fr87,fr213,fr182,fr166,fr12,fr49,fr186,fr46,fr32,fr202,fr7,fr18,fr21,fr203,fr25,fr206,fr154],[1,407160280,217377690,29088900,1854762500,5864221400,3690440500,14556482180,157988850,12211510550,328556650,21312700,45380500,(-24184400),(-717073850),2301397050,5864217400]⟩,⟨[fr87,fr208,fr125,fr18,fr166,fr9,fr206,fr203,fr31,fr21,fr32,fr134,fr202,fr154,fr7,fr180,fr25],[1,1086888450,1835678000,21312700,29088900,27595100,127620150,(-24184400),859546300,45380500,157988850,1954261800,1342626050,429775150,328556650,429775150,1456703050]⟩,⟨[fr87,fr32,fr18,fr186,fr49,fr166,fr25,fr154,fr21,fr125,fr206,fr13,fr7,fr214,fr203,fr26,fr202],[1,157988850,21312700,792071300,67483000,29088900,7518450,67479000,45380500,1043606700,127620150,370119200,328556650,27595100,(-24184400),724592300,618033750]⟩,⟨[fr87,fr25,fr206,fr203,fr182,fr31,fr166,fr18,fr126,fr141,fr34,fr13,fr185,fr154,fr202,fr173,fr21],[3,(-115420150),796786950,(-72553200),41392650,4549978800,87266700,63938100,1971339900,(-6205429600),511703400,1196178200,2928115900,1306241000,4061709250,892314500,136141500]⟩,⟨[fr87,fr18,fr206,fr194,fr207,fr32,fr26,fr166,fr25,fr21,fr31,fr96,fr19,fr178,fr7,fr195,fr125],[2,42625400,531191300,27595100,4061709250,315977700,2473546585,58177800,(-5444190300),90761000,5932410615,48368800,2270970785,916499195,657113300,674961320,1952287215]⟩,⟨[fr87,fr25,fr226,fr203,fr166,fr208,fr125,fr21,fr18,fr154,fr206,fr202,fr7,fr214,fr49,fr32,fr13],[1,3175803650,859550300,(-24184400),29088900,2376213900,1835678000,45380500,21312700,859550300,127620150,2202176350,328556650,27595100,859554300,157988850,1954261800]⟩,⟨[fr87,fr25,fr7,fr94,fr203,fr21,fr26,fr178,fr18,fr202,fr13,fr166,fr154,fr32,fr31,fr206,fr200],[3,(-253395650),985669950,5507034000,(-72553200),136141500,571743450,2567861950,63938100,6269317250,1927742250,87266700,7545768900,473966550,4177738850,1210713450,82785300]⟩,⟨[fr87,fr32,fr94,fr203,fr206,fr25,fr26,fr154,fr21,fr31,fr166,fr178,fr7,fr202,fr200,fr13,fr18],[3,473966550,5507034000,(-72553200),1210713450,(-253395650),571743450,7545768900,136141500,4177738850,87266700,2567861950,985669950,6269317250,82785300,1927742250,63938100]⟩]
private theorem frk17:FQ.allOk 17 frc17=true:=by decide +kernel
@[reducible] private noncomputable def frc18:List FQ.C:=[⟨[fr87,fr11,fr9,fr25,fr166,fr229,fr18,fr26,fr34,fr154,fr230,fr231,fr21,fr10,fr12,fr24,fr13,fr31],[3,1425728340,82785300,(-295096170),87266700,(-1923656590),63938100,1698534120,511703400,(-1698534120),330003720,24184400,136141500,1425728340,195879360,1971339900,1585600380,4549978800]⟩,⟨[fr87,fr229,fr18,fr178,fr166,fr34,fr154,fr11,fr232,fr3,fr25,fr13,fr231,fr7,fr9,fr39,fr31,fr156],[3,(-1566563150),63938100,111591700,87266700,35674650,(-1296804000),2583636600,263048700,136141500,(-101233950),360737100,24184400,476028750,82785300,339760800,3146568800,1291818300]⟩,⟨[fr87,fr31,fr40,fr18,fr21,fr233,fr23,fr34,fr25,fr166,fr154,fr229,fr39,fr13,fr14,fr19,fr195],[9,7545348700,6604116000,191814300,408424500,1645293150,248355900,1535110200,(-1105251300),261800100,(-3924356000),8429092950,4172711900,7597133900,217659600,12348390100,2928115900]⟩,⟨[fr87,fr9,fr31,fr21,fr7,fr24,fr18,fr10,fr19,fr11,fr26,fr166,fr234,fr25,fr178,fr13,fr185,fr235],[1,27595100,1380238900,45380500,170567800,315977700,21312700,255240300,439399200,255240300,409262100,29088900,38422650,(-75155600),136420700,1124848600,93829400,24184400]⟩,⟨[fr329,fr330,fr325,fr31,fr331,fr19,fr12,fr332,fr333,fr328,fr320,fr326,fr8,fr28,fr32,fr24,fr14,fr246],[3,3693530400,124179900,2491681800,3693530400,7918872400,2446807300,745088400,3693530400,193097700,(-970047950),(-1659865250),827685900,29600000,237421500,2958885900,1552261200,1917436500]⟩,⟨[fr329,fr328,fr332,fr325,fr330,fr326,fr320,fr5,fr32,fr19,fr7,fr22,fr12,fr334,fr246,fr14,fr331,fr17],[1,64365900,248362800,41393300,148000000,(-294827550),(-64888450),1527176800,276288150,500714000,433947650,275895300,1435045900,14800000,639145500,517420400,148000000,494720900]⟩,⟨[fr329,fr320,fr331,fr22,fr326,fr332,fr34,fr325,fr8,fr19,fr335,fr6,fr330,fr5,fr328,fr14,fr12,fr246],[1,(-64888450),444000000,178616200,(-294827550),248362800,157659500,41393300,255331450,500714000,14800000,433947650,444000000,343176800,64365900,517420400,230941200,639145500]⟩,⟨[fr329,fr43,fr32,fr325,fr148,fr7,fr338,fr328,fr22,fr14,fr246,fr331,fr330,fr332,fr125,fr326,fr46,fr320],[1,1032455900,276288150,41393300,248823200,433947650,14800000,64365900,323072100,517420400,639145500,1184000000,1184000000,248362800,1824021700,(-294827550),1637537200,(-64888450)]⟩,⟨[fr329,fr328,fr14,fr32,fr326,fr43,fr331,fr7,fr134,fr148,fr246,fr332,fr342,fr320,fr325,fr338,fr125,fr22],[1,64365900,517420400,276288150,(-294827550),1032455900,1184000000,433947650,730462800,248823200,639145500,248362800,1184000000,(-64888450),41393300,14800000,1824021700,2691072100]⟩,⟨[fr329,fr332,fr328,fr14,fr32,fr320,fr343,fr43,fr129,fr125,fr246,fr22,fr344,fr345,fr325,fr134,fr326,fr7],[3,745088400,193097700,1552261200,828864450,(-46665350),29600000,3171367700,3693530400,5472065100,1917436500,4521216300,444000000,444000000,124179900,1303388400,(-736482650),1301842950]⟩,⟨[fr329,fr36,fr49,fr331,fr328,fr325,fr320,fr14,fr333,fr9,fr352,fr7,fr332,fr342,fr246,fr353,fr125,fr32],[1,794186100,1833979100,639176800,64365900,41393300,(-1375),517420400,639176800,29600000,2146248900,433947650,248362800,639176800,639145500,229940475,1029835600,276288150]⟩,⟨[fr370,fr19,fr337,fr9,fr10,fr14,fr328,fr13,fr246,fr90,fr34,fr350,fr371,fr17,fr332,fr366,fr320,fr24],[1,107022580,648572540,29600000,429249780,517420400,64365900,600585820,209895720,67797340,157659500,418782030,648572540,1507070100,248362800,41393300,(-106056330),867895300]⟩,⟨[fr370,fr332,fr328,fr373,fr9,fr7,fr17,fr13,fr12,fr348,fr337,fr350,fr246,fr10,fr319,fr320,fr371,fr14],[1,248362800,64365900,67797340,29600000,157659500,1507070100,493563240,77169520,184192100,464380440,418782030,209895720,429249780,41393300,(-38258990),648572540,517420400]⟩,⟨[fr370,fr34,fr328,fr337,fr19,fr24,fr320,fr10,fr332,fr14,fr13,fr17,fr97,fr324,fr319,fr95,fr246,fr376],[1,157659500,64365900,29600000,1308550700,867895300,(-112055325),128867750,248362800,517420400,1485278000,1536670100,878363050,29600000,41393300,607773550,510277750,141593675]⟩,⟨[fr383,fr332,fr19,fr384,fr10,fr34,fr14,fr385,fr51,fr9,fr320,fr246,fr381,fr13,fr386,fr321,fr17,fr24],[1,248362800,1616555300,459880950,51866600,157659500,517420400,64365900,483577000,29600000,(-418493200),587278900,41393300,1461546000,395515050,961160750,1507070100,867895300]⟩,⟨[fr383,fr9,fr24,fr385,fr320,fr34,fr388,fr14,fr13,fr19,fr246,fr384,fr332,fr17,fr10,fr389,fr321,fr51],[1,29600000,867895300,64365900,(-105764750),157659500,41393300,517420400,1461546000,1616555300,587278900,459880950,248362800,1507070100,51866600,395515050,961160750,483577000]⟩,⟨[fr383,fr17,fr392,fr320,fr19,fr9,fr385,fr123,fr391,fr14,fr246,fr321,fr10,fr24,fr13,fr332,fr34,fr384],[3,4521210300,1428333650,(-241796900),2915357900,88800000,193097700,(-483577000),124179900,1552261200,1278259700,3850636250,639176800,2603685900,2450330000,745088400,472978500,1621431350]⟩,⟨[fr383,fr94,fr401,fr385,fr51,fr9,fr402,fr13,fr320,fr384,fr7,fr246,fr403,fr396,fr31,fr24,fr10,fr332],[1,1616555300,41393300,64365900,483577000,29600000,312728450,1461546000,(-20703650),459880950,157659500,587278900,227667350,517420400,109485200,552576300,51866600,248362800]⟩,⟨[fr383,fr293,fr246,fr24,fr22,fr10,fr19,fr51,fr384,fr34,fr332,fr320,fr401,fr9,fr17,fr403,fr130,fr13],[1,(-517420400),587278900,867895300,754188700,51866600,1616555300,483577000,82786600,157659500,248362800,(-289761500),41393300,29600000,1507070100,227667350,64365900,2215734700]⟩,⟨[fr383,fr384,fr9,fr332,fr320,fr295,fr393,fr13,fr130,fr7,fr246,fr408,fr8,fr94,fr401,fr10,fr22,fr138],[3,248359800,88800000,745088400,(-25350),517420400,1450731000,6543705150,193097700,472978500,1761836700,(-165581650),328455600,4849665900,124179900,155599800,1830611550,103498950]⟩,⟨[fr383,fr22,fr24,fr332,fr121,fr384,fr130,fr17,fr246,fr34,fr9,fr19,fr409,fr320,fr396,fr401,fr51,fr13],[1,728255400,867895300,248362800,25933300,82786600,64365900,1507070100,639145500,157659500,29600000,1824021700,227667350,(-227675800),517420400,41393300,483577000,2371334500]⟩,⟨[fr370,fr9,fr332,fr24,fr320,fr34,fr375,fr14,fr12,fr94,fr11,fr10,fr3,fr153,fr319,fr350,fr337,fr412],[1,29600000,248362800,867895300,(-34827550),157659500,436218850,517420400,4347419600,1507070100,526947300,1166092800,64365900,1842107550,41393300,1155625050,1016994050,(-1016994050)]⟩,⟨[fr370,fr328,fr388,fr412,fr24,fr10,fr320,fr13,fr34,fr350,fr337,fr14,fr332,fr413,fr19,fr17,fr246,fr9],[1,64365900,41393300,(-648572540),867895300,429249780,(-151024110),600585820,157659500,418782030,648572540,517420400,248362800,67797340,107022580,1507070100,209895720,29600000]⟩,⟨[fr370,fr10,fr34,fr14,fr17,fr9,fr398,fr348,fr320,fr246,fr414,fr13,fr332,fr40,fr153,fr3,fr415,fr19],[3,880965300,472978500,1240272850,5101985500,88800000,311988350,1742325600,(-60551350),1036471200,124179900,757810500,745088400,2623290900,725365500,193097700,580775200,205878300]⟩,⟨[fr370,fr13,fr320,fr348,fr12,fr137,fr417,fr350,fr381,fr49,fr328,fr14,fr9,fr332,fr418,fr10,fr412,fr172],[3,1704757300,594189775,867895300,98692400,472978500,147375125,584143350,124179900,5823100200,193097700,1552261200,88800000,745088400,741720950,433994600,(-1609616250),560168950]⟩,⟨[fr370,fr10,fr381,fr418,fr320,fr412,fr125,fr7,fr419,fr49,fr246,fr14,fr9,fr32,fr328,fr332,fr172,fr13],[1,51866600,41393300,241788500,541938550,(-241788500),649401300,433947650,394786050,2426832000,103701900,517420400,29600000,276288150,64365900,248362800,677973400,764752600]⟩,⟨[fr370,fr32,fr412,fr9,fr398,fr381,fr49,fr328,fr421,fr10,fr332,fr13,fr7,fr417,fr320,fr350,fr172,fr246],[1,276288150,(-583071580),29600000,517420400,41393300,1227523980,64365900,583071580,601773320,248362800,1314659320,433947650,154059110,629667940,805200510,886597040,37372180]⟩,⟨[fr370,fr183,fr12,fr415,fr9,fr381,fr320,fr246,fr332,fr172,fr19,fr32,fr10,fr422,fr328,fr49,fr14,fr7],[4,833967575,3650214150,1712330625,118400000,165573200,588610000,1381961600,993451200,343177300,6247819350,1105152600,1174620400,5136991875,257463600,14888715350,2069681600,1735790600]⟩,⟨[fr370,fr381,fr332,fr10,fr12,fr32,fr320,fr415,fr7,fr172,fr246,fr328,fr9,fr183,fr19,fr14,fr422,fr49],[4,165573200,993451200,1174620400,3650214150,1105152600,588610000,1712330625,1735790600,343177300,1381961600,257463600,118400000,833967575,6247819350,2069681600,5136991875,14888715350]⟩,⟨[fr370,fr417,fr246,fr32,fr381,fr9,fr14,fr13,fr94,fr328,fr320,fr419,fr17,fr433,fr412,fr332,fr426,fr7],[1,(-146827550),639145500,276288150,41393300,29600000,517420400,3176084500,1824021700,64365900,1569731400,2156716650,1829297300,639176800,639176800,248362800,2146248900,433947650]⟩,⟨[fr370,fr412,fr381,fr434,fr7,fr10,fr12,fr435,fr14,fr417,fr328,fr320,fr9,fr350,fr11,fr32,fr332,fr94],[4,(-5910083750),165573200,5910083750,1735790600,2822263650,4494925550,5526322650,2069681600,823821625,257463600,(-3598997175),118400000,8306715300,265681650,1105152600,993451200,501957750]⟩,⟨[fr370,fr13,fr94,fr381,fr426,fr332,fr320,fr412,fr419,fr398,fr9,fr246,fr7,fr328,fr32,fr422,fr10,fr17],[1,1414153900,649401300,41393300,1040656150,248362800,783727050,(-120894250),119154150,517420400,29600000,345490400,433947650,64365900,276288150,120894250,293655100,2019219200]⟩]
private theorem frk18:FQ.allOk 17 frc18=true:=by decide +kernel
@[reducible] private noncomputable def frc19:List FQ.C:=[⟨[fr370,fr412,fr7,fr419,fr94,fr328,fr422,fr32,fr10,fr426,fr13,fr398,fr320,fr381,fr332,fr17,fr9,fr246],[1,(-120894250),433947650,119154150,649401300,64365900,120894250,276288150,293655100,1040656150,1414153900,517420400,783727050,41393300,248362800,2019219200,29600000,345490400]⟩,⟨[fr370,fr415,fr348,fr327,fr438,fr12,fr320,fr9,fr246,fr185,fr439,fr14,fr31,fr337,fr319,fr3,fr332,fr19],[54,11857901175,14045520400,472978500,96634888050,192581946925,(-62539407000),1125421500,34513857000,62894257200,(-12658472700),27940701600,1030308975,23893075625,2235238200,3475758600,13411591200,25456569525]⟩,⟨[fr370,fr94,fr327,fr14,fr332,fr246,fr354,fr419,fr125,fr24,fr439,fr412,fr415,fr320,fr442,fr9,fr319,fr3],[36,31314079125,315319000,18627134400,8941060800,23009238000,39635430125,8828959500,34350702075,28091040800,(-8438981800),41929504800,26662779975,(-32863978500),51179819450,750281000,1490158800,2317172400]⟩,⟨[fr370,fr13,fr419,fr94,fr320,fr3,fr319,fr426,fr412,fr183,fr14,fr439,fr80,fr327,fr17,fr246,fr332,fr324],[9,3595822350,18789905610,9393435100,6115828110,579293100,372539700,9077919740,581719000,2430300040,4656783600,(-2484885950),7022760200,78829750,18690434620,5752309500,2235265200,187570250]⟩,⟨[fr370,fr31,fr319,fr320,fr7,fr439,fr443,fr14,fr32,fr12,fr332,fr415,fr337,fr3,fr94,fr438,fr246,fr185],[2,3411303000,82786600,(-3041211000),867895300,(-589655100),29600000,1034840800,552576300,8520343575,496725600,439181525,1613544575,128731800,2318972575,4545652150,1278291000,2462353600]⟩,⟨[fr370,fr172,fr246,fr3,fr444,fr443,fr412,fr17,fr319,fr320,fr7,fr32,fr439,fr14,fr13,fr94,fr332,fr419],[1,1113483700,639145500,64365900,541588400,14800000,689588400,254943700,41393300,736934350,433947650,276288150,(-294827550),517420400,2554484500,1824021700,248362800,2257539850]⟩,⟨[fr370,fr14,fr337,fr246,fr419,fr319,fr3,fr412,fr332,fr445,fr174,fr415,fr320,fr7,fr32,fr13,fr125,fr439],[9,4656783600,1241528850,5752309500,13636956450,372539700,579293100,13744591200,2235265200,133200000,4558334750,5439373350,(-48493050),3905528850,2486593350,4700714650,23638530050,(-2653447950)]⟩,⟨[fr370,fr3,fr19,fr14,fr439,fr319,fr412,fr415,fr7,fr12,fr246,fr419,fr32,fr332,fr17,fr446,fr320,fr422],[3,193097700,8041513800,1552261200,(-1328482650),124179900,8961216300,3410967400,1301842950,2569448700,1917436500,6913652150,828864450,745088400,13199863600,88800000,(-312164350),1715685900]⟩,⟨[fr370,fr246,fr332,fr446,fr419,fr7,fr17,fr415,fr12,fr439,fr422,fr14,fr19,fr32,fr319,fr3,fr320,fr412],[3,1917436500,745088400,88800000,6913652150,1301842950,13199863600,3410967400,2569448700,(-1328482650),1715685900,1552261200,8041513800,828864450,124179900,193097700,(-312164350),8961216300]⟩,⟨[fr370,fr332,fr13,fr419,fr320,fr7,fr246,fr328,fr12,fr9,fr337,fr17,fr447,fr324,fr398,fr185,fr319,fr24],[4,993451200,392820125,1443770600,(-147331150),630638000,2556582000,257463600,5675364000,61220375,57179625,6085460025,701669450,57179625,2069681600,3242862700,165573200,2210305200]⟩,⟨[fr370,fr13,fr17,fr24,fr332,fr448,fr325,fr328,fr51,fr10,fr34,fr320,fr337,fr19,fr415,fr246,fr228,fr9],[1,1921426950,1660363750,867895300,248362800,(-252231950),41393300,64365900,483577000,51866600,157659500,(-274524800),459880950,1616555300,153293650,587278900,(-517420400),29600000]⟩,⟨[fr370,fr34,fr320,fr19,fr325,fr448,fr415,fr412,fr3,fr10,fr246,fr13,fr24,fr228,fr337,fr9,fr332,fr17],[3,472978500,(-2950980100),1948203900,124179900,(-1723849850),338986700,(-725365500),193097700,880965300,1036471200,3225501600,2603685900,(-1552261200),1742325600,88800000,745088400,4860197000]⟩,⟨[fr370,fr332,fr9,fr449,fr13,fr246,fr12,fr398,fr337,fr17,fr10,fr348,fr185,fr328,fr325,fr415,fr320,fr7],[8,1986902400,236800000,861924925,4162823050,4487773050,2331893200,4139363200,692119100,12778446100,625390950,1473536800,3237241550,514927200,331146400,721885300,(-3502298175),1261276000]⟩,⟨[fr370,fr34,fr40,fr153,fr13,fr415,fr320,fr17,fr348,fr325,fr19,fr246,fr332,fr350,fr450,fr9,fr328,fr10],[3,472978500,2623290900,725365500,757810500,580775200,(-33035150),5101985500,1742325600,124179900,205878300,1036471200,745088400,722852450,517420400,88800000,193097700,880965300]⟩,⟨[fr370,fr415,fr24,fr34,fr320,fr350,fr332,fr13,fr10,fr246,fr17,fr450,fr325,fr9,fr337,fr19,fr153,fr3],[3,580775200,2603685900,472978500,(-226132850),722852450,745088400,2500136100,880965300,1036471200,5101985500,517420400,124179900,88800000,1742325600,1948203900,725365500,193097700]⟩,⟨[fr370,fr320,fr415,fr34,fr332,fr350,fr153,fr246,fr40,fr450,fr328,fr17,fr10,fr19,fr348,fr325,fr13,fr9],[3,(-33035150),580775200,472978500,745088400,722852450,725365500,1036471200,2623290900,517420400,193097700,5101985500,880965300,205878300,1742325600,124179900,757810500,88800000]⟩,⟨[fr370,fr348,fr398,fr451,fr246,fr9,fr337,fr320,fr7,fr19,fr415,fr325,fr332,fr51,fr10,fr328,fr17,fr13],[1,184192100,265188450,252231950,587278900,29600000,275688850,(-513800250),157659500,1432363200,153293650,41393300,248362800,483577000,51866600,64365900,1660363750,1737234850]⟩,⟨[fr455,fr22,fr15,fr16,fr26,fr23,fr5,fr19,fr18,fr332,fr456,fr17,fr11,fr24,fr20,fr14,fr21,fr12],[9,5943040184,401112864,91425250,617154754,160028504,12444331548,2247094772,94816800,2434432500,298964465,5815766302,2173528800,7497406700,(-2493928133),5024304900,400878612,10857510068]⟩,⟨[fr455,fr44,fr28,fr13,fr18,fr24,fr14,fr32,fr19,fr8,fr11,fr332,fr456,fr27,fr20,fr15,fr21,fr31],[1,1118616620,9313102,930782370,10535200,1046386024,558256100,40663948,1808694200,375842680,241503200,270492500,268857948,1118616620,(-512742800),44568096,44542068,429237320]⟩,⟨[fr455,fr19,fr37,fr20,fr21,fr332,fr11,fr38,fr17,fr456,fr5,fr18,fr14,fr15,fr7,fr32,fr26,fr12],[1,300499506,91471720,(-279654155),44542068,270492500,241503200,13969653,479834505,35769303,1215066240,10535200,558256100,44568096,467314400,284463900,327617870,921937786]⟩,⟨[fr455,fr9,fr126,fr15,fr11,fr363,fr34,fr21,fr141,fr18,fr20,fr346,fr41,fr14,fr332,fr23,fr173,fr13],[60,333632343,56077728000,2674085760,14490192000,45186983190,10971030000,2672524080,108521652000,632112000,(-14633091120),138277969720,591696931,33495366000,16229550000,159332155,47176422325,71263568093]⟩,⟨[fr455,fr24,fr456,fr14,fr5,fr157,fr20,fr23,fr28,fr19,fr17,fr22,fr89,fr18,fr21,fr12,fr26,fr11],[6,6156324300,982696658,3349536600,6467716032,267408576,(-1357867922),30497961,45712625,4393196098,1667733993,2743023456,1622955000,63211200,267252408,6476462962,30497961,1449019200]⟩,⟨[fr455,fr157,fr24,fr21,fr12,fr11,fr17,fr23,fr19,fr99,fr14,fr26,fr5,fr22,fr332,fr18,fr28,fr456],[6,267408576,6156324300,267252408,6476462962,1449019200,1667733993,30497961,4393196098,1357867922,3349536600,30497961,6467716032,2743023456,1622955000,63211200,45712625,717609580]⟩,⟨[fr455,fr14,fr11,fr456,fr17,fr34,fr459,fr461,fr13,fr21,fr9,fr36,fr460,fr37,fr40,fr332,fr15,fr39],[1,558256100,241503200,307548,536299800,182850500,233657200,1494459300,971325600,44542068,27939306,1341379800,10535200,1027144900,467314400,270492500,44568096,467314400]⟩,⟨[fr455,fr39,fr456,fr17,fr460,fr40,fr11,fr332,fr37,fr459,fr21,fr36,fr461,fr9,fr14,fr34,fr15,fr13],[1,467314400,307548,536299800,10535200,467314400,241503200,270492500,1027144900,233657200,44542068,1341379800,1494459300,27939306,558256100,182850500,44568096,971325600]⟩,⟨[fr455,fr459,fr461,fr460,fr36,fr9,fr40,fr39,fr332,fr17,fr13,fr15,fr11,fr34,fr21,fr37,fr14,fr456],[1,233657200,1494459300,10535200,1341379800,27939306,467314400,467314400,270492500,536299800,971325600,44568096,241503200,182850500,44542068,1027144900,558256100,307548]⟩,⟨[fr455,fr36,fr21,fr461,fr460,fr40,fr34,fr17,fr332,fr456,fr15,fr37,fr459,fr11,fr14,fr9,fr13,fr39],[1,1341379800,44542068,1494459300,10535200,467314400,182850500,536299800,270492500,307548,44568096,1027144900,233657200,241503200,558256100,27939306,971325600,467314400]⟩,⟨[fr455,fr18,fr73,fr14,fr332,fr19,fr459,fr10,fr26,fr21,fr24,fr11,fr15,fr12,fr461,fr456,fr34,fr31],[1,10535200,13969653,558256100,270492500,470335378,373353730,522615184,588925462,44542068,934628800,764118384,44568096,752101914,1566801172,129468878,182850500,735231735]⟩,⟨[fr464,fr456,fr9,fr19,fr34,fr18,fr31,fr85,fr332,fr21,fr24,fr11,fr463,fr14,fr13,fr86,fr51],[1,657951239,27939306,1808694200,182850500,10535200,805080000,934628800,270492500,44542068,934628800,241503200,44568096,558256100,1998470500,990972283,559830500]⟩,⟨[fr464,fr85,fr21,fr13,fr86,fr11,fr10,fr34,fr24,fr31,fr9,fr456,fr19,fr372,fr332,fr14,fr18,fr157],[3,3363716900,133626204,3196259000,4092577849,1284340100,559830500,548551500,2803886400,2415240000,83817918,3093514717,3186760600,139957625,811477500,1674768300,31605600,133704288]⟩,⟨[fr464,fr14,fr18,fr9,fr13,fr332,fr97,fr11,fr24,fr86,fr76,fr34,fr157,fr10,fr3,fr31,fr19,fr456],[3,1674768300,31605600,83817918,6559975900,811477500,3363716900,1284340100,2803886400,728860949,(-139957625),548551500,133704288,559830500,133626204,2415240000,3186760600,143339271]⟩,⟨[fr470,fr321,fr381,fr9,fr13,fr471,fr51,fr14,fr454,fr384,fr332,fr24,fr386,fr472,fr31,fr11,fr148,fr19],[1,990972283,44568096,182850500,1998470500,44542068,559830500,27939306,423986491,467314400,270492500,934628800,412237132,10535200,805080000,241503200,558256100,1808694200]⟩]
private theorem frk19:FQ.allOk 17 frc19=true:=by decide +kernel
@[reducible] private noncomputable def frc20:List FQ.C:=[⟨[fr470,fr148,fr13,fr454,fr384,fr51,fr14,fr388,fr332,fr471,fr389,fr11,fr31,fr321,fr24,fr472,fr9,fr19],[1,558256100,1998470500,100885551,467314400,559830500,27939306,44568096,270492500,44542068,412237132,241503200,805080000,990972283,934628800,10535200,182850500,1808694200]⟩,⟨[fr470,fr395,fr476,fr9,fr51,fr14,fr11,fr471,fr24,fr454,fr472,fr13,fr402,fr19,fr397,fr31,fr332,fr384],[1,99720145,558256100,182850500,559830500,27939306,241503200,44542068,934628800,357169859,10535200,1998470500,412237132,1808694200,44568096,805080000,270492500,467314400]⟩,⟨[fr464,fr126,fr346,fr456,fr10,fr34,fr128,fr141,fr475,fr130,fr9,fr13,fr124,fr332,fr11,fr31,fr14,fr123],[3,2803886400,3363716900,29985,559830500,548551500,31605600,3186760600,133704288,133626204,83817918,3373215300,2634855951,811477500,1284340100,2415240000,1674768300,(-559830500)]⟩,⟨[fr470,fr13,fr31,fr478,fr472,fr19,fr403,fr24,fr14,fr384,fr8,fr332,fr51,fr11,fr484,fr454,fr401,fr9],[1,2733756516,69793984,44542068,10535200,1808694200,256824623,934628800,27939306,99671392,735286016,270492500,559830500,241503200,(-558256100),314306462,44568096,182850500]⟩,⟨[fr470,fr13,fr9,fr409,fr476,fr31,fr11,fr472,fr19,fr8,fr478,fr384,fr14,fr51,fr332,fr401,fr454,fr24],[1,2733756516,182850500,256824623,558256100,69793984,241503200,10535200,1808694200,735286016,44542068,99671392,27939306,559830500,270492500,44568096,269699608,934628800]⟩,⟨[fr497,fr51,fr19,fr454,fr11,fr31,fr448,fr498,fr337,fr415,fr24,fr332,fr325,fr499,fr14,fr13,fr34,fr9],[3,1679491500,5426082600,1220311546,724509600,1947925600,(-909169949),31605600,1401943200,467314400,2803886400,811477500,133704288,(-1674768300),83817918,7397354700,133626204,548551500]⟩]
private theorem frk20:FQ.allOk 17 frc20=true:=by decide +kernel
@[reducible] private noncomputable def frc21:List FQ.C:=[⟨[fr87,fr34,fr26,fr24,fr31,fr104,fr105,fr9,fr12,fr25,fr10,fr89,fr106,fr13,fr107,fr108,fr14,fr11,fr109],[1,170567800,566178040,657113300,1516659600,141544510,29088900,27595100,65293120,(-316794220),255240300,625095930,45380500,528533460,220002480,74851310,24184400,255240300,21312700]⟩,⟨[fr87,fr26,fr25,fr104,fr114,fr11,fr31,fr10,fr9,fr34,fr12,fr24,fr109,fr107,fr89,fr115,fr13,fr116,fr14],[1,566178040,(-490945710),141544510,120231810,255240300,1516659600,255240300,27595100,170567800,65293120,657113300,21312700,220002480,625095930,29088900,528533460,45380500,24184400]⟩,⟨[fr87,fr9,fr13,fr24,fr109,fr104,fr10,fr11,fr118,fr25,fr89,fr12,fr106,fr26,fr107,fr14,fr34,fr31,fr119],[1,27595100,528533460,657113300,21312700,141544510,255240300,255240300,29088900,(-574336200),625095930,65293120,45380500,566178040,220002480,24184400,170567800,1516659600,74851310]⟩,⟨[fr87,fr118,fr34,fr14,fr9,fr104,fr107,fr24,fr106,fr109,fr19,fr26,fr89,fr121,fr8,fr13,fr31,fr25],[3,87266700,511703400,72553200,82785300,200079600,360602200,1971339900,136141500,63938100,4064625200,800318400,78856350,382860450,1114165750,6548441300,3435813050,(-600238950)]⟩,⟨[fr87,fr11,fr26,fr142,fr104,fr12,fr39,fr107,fr92,fr10,fr7,fr31,fr96,fr3,fr25,fr106,fr9,fr109,fr13],[1,255240300,460852140,29088900,141544510,170619020,105325900,220002480,649280330,255240300,170567800,1516659600,24184400,12415390,(-1111519050),32965110,27595100,21312700,528533460]⟩,⟨[fr377,fr17,fr246,fr94,fr10,fr337,fr13,fr34,fr378,fr107,fr350,fr379,fr380,fr14,fr24,fr9,fr320,fr381,fr382],[1,1400047520,345490400,107022580,293655100,648572540,464991140,157659500,248362800,135594680,418782030,162143135,97777235,517420400,867895300,29600000,(-173852295),41393300,64365900]⟩,⟨[fr377,fr10,fr387,fr34,fr382,fr9,fr350,fr320,fr19,fr246,fr14,fr388,fr24,fr107,fr378,fr379,fr13,fr337,fr17],[1,293655100,97777235,157659500,64365900,29600000,418782030,(-158861660),107022580,345490400,517420400,41393300,867895300,135594680,248362800,162143135,464991140,648572540,1507070100]⟩,⟨[fr377,fr24,fr390,fr350,fr391,fr94,fr34,fr382,fr17,fr246,fr378,fr10,fr107,fr13,fr337,fr320,fr379,fr14,fr9],[1,867895300,97777235,418782030,41393300,107022580,157659500,64365900,1400047520,345490400,248362800,293655100,135594680,464991140,648572540,(-350837525),162143135,517420400,29600000]⟩,⟨[fr377,fr246,fr378,fr8,fr17,fr398,fr348,fr337,fr320,fr382,fr379,fr399,fr10,fr400,fr9,fr94,fr7,fr107,fr13],[3,1036471200,745088400,299812700,4812681400,1552261200,552576300,1213253700,(-2655585600),193097700,441457500,124179900,880965300,2448832050,88800000,8341600,472978500,346821500,1262134900]⟩,⟨[fr423,fr331,fr328,fr24,fr94,fr13,fr378,fr424,fr246,fr417,fr14,fr9,fr17,fr320,fr342,fr425,fr7,fr381,fr426],[1,639176800,64365900,552576300,1824021700,3176084500,248362800,2156716650,639145500,(-146827550),517420400,29600000,1829297300,1569731400,639176800,639176800,157659500,41393300,2146248900]⟩,⟨[fr423,fr174,fr436,fr320,fr426,fr246,fr10,fr9,fr13,fr421,fr7,fr32,fr344,fr328,fr381,fr437,fr378,fr94,fr345],[8,2168927775,721885300,5316583200,6895399400,2763923200,2349240800,236800000,21457282625,1934308000,3471581200,2210305200,231347900,514927200,331146400,4139363200,1986902400,9298446175,231347900]⟩,⟨[fr423,fr319,fr327,fr13,fr320,fr94,fr126,fr439,fr378,fr324,fr172,fr14,fr3,fr331,fr342,fr246,fr425,fr17,fr424],[9,372539700,78829750,22770082750,20697628350,16416195300,7022760200,(-2484885950),2235265200,187570250,30950620100,4656783600,579293100,12151500200,12151500200,5752309500,12733219200,28679774700,33371705850]⟩,⟨[fr423,fr327,fr442,fr126,fr246,fr436,fr3,fr344,fr94,fr424,fr125,fr378,fr14,fr439,fr425,fr345,fr320,fr319,fr9],[36,315319000,51179819450,28091040800,23009238000,26662779975,2317172400,39635430125,31314079125,8828959500,34350702075,8941060800,18627134400,(-8438981800),41929504800,39635430125,(-32863978500),1490158800,750281000]⟩,⟨[fr457,fr19,fr33,fr18,fr20,fr11,fr456,fr378,fr14,fr17,fr29,fr22,fr32,fr7,fr12,fr21,fr15,fr30,fr5],[1,21106446,13969653,10535200,(-279654155),241503200,35769303,270492500,558256100,662777945,139696530,375842680,284463900,467314400,729038546,44542068,44568096,139696530,1398009680]⟩,⟨[fr457,fr17,fr18,fr15,fr30,fr5,fr21,fr35,fr29,fr456,fr20,fr19,fr378,fr14,fr6,fr22,fr11,fr13,fr34],[1,12520105,10535200,44568096,419089590,280437440,44542068,13969653,419089590,35769303,(-279654155),313190520,270492500,558256100,467314400,467314400,241503200,292084074,182850500]⟩,⟨[fr457,fr30,fr378,fr11,fr42,fr32,fr19,fr20,fr12,fr18,fr41,fr21,fr456,fr31,fr7,fr15,fr22,fr29,fr14],[3,3283129550,811477500,724509600,69587170,853391700,5430930848,(-978136805),4848248,31605600,41908959,133626204,246482249,2136108035,1401943200,133704288,1826532880,3283129550,1674768300]⟩,⟨[fr457,fr456,fr44,fr29,fr11,fr14,fr41,fr32,fr7,fr36,fr20,fr8,fr21,fr15,fr18,fr30,fr125,fr378,fr47],[15,397365205,9114619175,3891257245,3622548000,8373841500,167792493,4266958500,7009716000,1269527095,(-4055637985),9828536100,668131020,668521440,158028000,3891257245,25860885905,4057387500,27834868]⟩,⟨[fr457,fr30,fr5,fr20,fr14,fr15,fr31,fr11,fr44,fr378,fr29,fr6,fr34,fr73,fr18,fr40,fr19,fr456,fr21],[1,614724044,1044380,(-279654155),558256100,44568096,78951615,241503200,363151666,270492500,614724044,655235740,182850500,13969653,10535200,375842680,496133960,35769303,44542068]⟩,⟨[fr465,fr34,fr88,fr19,fr14,fr11,fr89,fr13,fr31,fr24,fr463,fr456,fr26,fr9,fr10,fr21,fr18,fr90,fr378],[1,182850500,672743380,165262360,558256100,652361160,467201443,616924080,805080000,934628800,44568096,134180399,672743380,27939306,410857960,44542068,10535200,65471355,270492500]⟩,⟨[fr465,fr24,fr21,fr88,fr378,fr14,fr34,fr19,fr26,fr11,fr18,fr456,fr10,fr157,fr31,fr466,fr89,fr9,fr13],[1,934628800,44542068,672743380,270492500,558256100,182850500,165262360,672743380,652361160,10535200,68709044,410857960,44568096,805080000,65471355,467201443,27939306,616924080]⟩,⟨[fr465,fr21,fr14,fr26,fr93,fr378,fr157,fr24,fr34,fr95,fr31,fr23,fr18,fr11,fr121,fr456,fr78,fr13,fr19],[1,44542068,558256100,27939306,878285317,270492500,44568096,934628800,182850500,562619726,777140694,27939306,10535200,241503200,55413741,88246444,140422496,2294328868,1808694200]⟩,⟨[fr474,fr13,fr473,fr11,fr24,fr120,fr113,fr378,fr9,fr111,fr34,fr19,fr112,fr123,fr86,fr14,fr456,fr10,fr31],[3,3196259000,133704288,1284340100,2803886400,1516626646,1681858450,811477500,83817918,31605600,548551500,3186760600,133626204,(-559830500),4092577849,1674768300,281790523,559830500,2415240000]⟩,⟨[fr474,fr378,fr112,fr111,fr456,fr143,fr19,fr123,fr24,fr10,fr11,fr34,fr9,fr13,fr122,fr113,fr31,fr482,fr101],[3,811477500,133626204,31605600,383742952,770473869,3186760600,(-559830500),2803886400,559830500,1284340100,548551500,83817918,3196259000,1249218070,1681858450,2415240000,133704288,1674768300]⟩,⟨[fr474,fr456,fr485,fr450,fr13,fr7,fr111,fr10,fr123,fr486,fr482,fr19,fr378,fr487,fr31,fr113,fr11,fr127,fr9],[3,38624955,(-212217769),558256100,2137353852,548551500,31605600,559830500,(-559830500),1706783400,133704288,1068950304,811477500,1058905148,708456600,299014176,1284340100,133626204,83817918]⟩,⟨[fr465,fr24,fr76,fr31,fr12,fr9,fr26,fr3,fr89,fr153,fr11,fr34,fr14,fr18,fr157,fr10,fr154,fr456,fr378],[3,2803886400,422244925,2415240000,1310859800,83817918,2244061000,133626204,1853266049,1129154300,2408745200,548551500,1674768300,31605600,133704288,1684235600,(-2244061000),143339271,811477500]⟩,⟨[fr465,fr13,fr19,fr34,fr21,fr178,fr9,fr26,fr168,fr31,fr14,fr11,fr24,fr18,fr10,fr154,fr378,fr456,fr89],[1,1206166275,689033200,182850500,44542068,109118925,27939306,607272025,44568096,695961075,558256100,521418450,934628800,10535200,279915250,(-279915250),270492500,52408415,118020883]⟩,⟨[fr465,fr19,fr34,fr9,fr178,fr96,fr13,fr11,fr153,fr39,fr456,fr18,fr10,fr3,fr40,fr14,fr489,fr378,fr31],[3,245283525,548551500,83817918,607272025,205767851,956937000,1564255350,839745750,1821816075,132133813,31605600,839745750,133626204,2661561825,1469000449,133704288,811477500,1807967975]⟩,⟨[fr465,fr154,fr21,fr89,fr11,fr13,fr2,fr169,fr14,fr378,fr31,fr469,fr12,fr39,fr26,fr7,fr156,fr456,fr9],[1,(-672743380),44542068,467201443,1063219120,40803760,10535200,65471355,558256100,270492500,394222040,44568096,24380240,189642600,72242820,182850500,410857960,6166408,27939306]⟩,⟨[fr465,fr26,fr178,fr3,fr23,fr177,fr39,fr11,fr125,fr456,fr157,fr46,fr31,fr154,fr378,fr179,fr18,fr14,fr16],[27,3268617838,15415851640,1202635836,480085512,(-7481784399),7497406700,6520586400,41337336700,385487755,1203338592,15655844592,4469844098,37332994644,7303297500,36716286287,284450400,15072914700,274275750]⟩,⟨[fr465,fr157,fr23,fr94,fr16,fr490,fr178,fr179,fr3,fr11,fr177,fr154,fr126,fr134,fr14,fr378,fr18,fr125,fr208],[27,1203338592,480085512,13473530132,274275750,13969211629,11827176794,51070985671,1202635836,6520586400,(-7481784399),37332994644,22492220100,8583710078,15072914700,7303297500,284450400,35361213268,21532049076]⟩,⟨[fr465,fr490,fr18,fr154,fr3,fr179,fr134,fr125,fr378,fr11,fr195,fr177,fr24,fr14,fr94,fr211,fr16,fr23,fr157],[45,31166803911,474084000,3085773770,2004393060,93003093981,30075752522,43165786388,12172162500,10867644000,11827176794,(-12469640665),37487033500,25121524500,38225452612,47713925254,457126250,800142520,2005564320]⟩,⟨[fr465,fr154,fr16,fr39,fr157,fr31,fr378,fr18,fr11,fr179,fr125,fr177,fr23,fr14,fr491,fr94,fr290,fr178,fr3],[57,104963042508,1123796223,20549195466,2540381472,37947818015,15418072500,600506400,13765682400,100755664565,44592219705,(-20153035293),468744219,31820597700,3719245561,37954154229,9805853514,39808170880,2538897876]⟩]
private theorem frk21:FQ.allOk 18 frc21=true:=by decide +kernel
@[reducible] private noncomputable def frc22:List FQ.C:=[⟨[fr465,fr125,fr11,fr492,fr26,fr378,fr179,fr178,fr3,fr94,fr154,fr177,fr291,fr31,fr39,fr14,fr18,fr157,fr23],[3,3391892262,724509600,119701805,749197482,811477500,2779317143,1306537960,133626204,1465262538,2685306516,(-587508711),548551500,2490146660,568927800,1674768300,31605600,133704288,83817918]⟩,⟨[fr465,fr23,fr14,fr31,fr11,fr378,fr39,fr493,fr18,fr94,fr3,fr16,fr26,fr157,fr177,fr178,fr154,fr179,fr125],[27,480085512,15072914700,20125688690,6520586400,7303297500,7497406700,385487755,284450400,15655844592,1202635836,274275750,3268617838,1203338592,(-7481784399),15415851640,37332994644,36716286287,25681492108]⟩,⟨[fr465,fr456,fr182,fr12,fr157,fr7,fr32,fr154,fr18,fr185,fr11,fr177,fr13,fr378,fr3,fr14,fr179,fr195,fr43],[3,47934031,41908959,3084114980,133704288,1401943200,853391700,419089590,31605600,2127549395,724509600,(-838962465),355770252,811477500,133626204,1674768300,4120403831,161842175,2091555650]⟩,⟨[fr465,fr179,fr154,fr182,fr7,fr11,fr456,fr46,fr125,fr378,fr177,fr186,fr3,fr18,fr157,fr32,fr49,fr14,fr26],[3,4120403831,742773940,41908959,1401943200,724509600,47934031,1933621318,2813006680,811477500,(-838962465),2613075920,133626204,31605600,133704288,853391700,2810911840,1674768300,2289391570]⟩,⟨[fr465,fr490,fr157,fr18,fr125,fr7,fr208,fr134,fr49,fr378,fr11,fr3,fr177,fr14,fr154,fr178,fr182,fr32,fr179],[3,1262537449,133704288,31605600,5426082600,1401943200,1965707220,355770252,529387310,811477500,724509600,133626204,(-838962465),1674768300,3355849860,978920090,41908959,853391700,5430875311]⟩,⟨[fr465,fr378,fr178,fr12,fr491,fr14,fr18,fr3,fr32,fr157,fr182,fr11,fr494,fr179,fr177,fr19,fr7,fr154,fr31],[3,811477500,1961773700,1294693140,703169771,1674768300,31605600,133626204,853391700,133704288,140194320,724509600,196570722,9362289751,(-1821816075),6720775740,1401943200,7287264300,453466300]⟩,⟨[fr465,fr378,fr26,fr492,fr11,fr14,fr134,fr178,fr31,fr495,fr7,fr177,fr18,fr32,fr3,fr125,fr157,fr154,fr179],[3,811477500,1401943200,231459029,724509600,1674768300,1971272100,1027144900,1388095100,83817918,1401943200,(-419872875),31605600,853391700,133626204,5426082600,133704288,1679491500,1885259351]⟩,⟨[fr465,fr179,fr32,fr18,fr493,fr31,fr26,fr125,fr177,fr157,fr178,fr19,fr378,fr7,fr154,fr3,fr14,fr11,fr182],[3,4120403831,853391700,31605600,47934031,1108702040,982853610,4798999242,(-838962465),133704288,1306537960,627083358,811477500,1401943200,3355849860,133626204,1674768300,724509600,41908959]⟩,⟨[fr465,fr173,fr154,fr3,fr456,fr34,fr126,fr182,fr18,fr141,fr157,fr177,fr14,fr11,fr378,fr31,fr185,fr179,fr13],[3,323684350,742773940,133626204,47934031,548551500,2803886400,41908959,31605600,(-5026221080),133704288,(-838962465),1674768300,724509600,811477500,2415240000,2613075920,4120403831,679454602]⟩,⟨[fr465,fr490,fr154,fr14,fr194,fr208,fr3,fr226,fr179,fr177,fr18,fr125,fr32,fr13,fr157,fr378,fr11,fr49,fr7],[1,2284858723,1398009680,558256100,13969653,3451255100,44542068,1537706210,3674304677,(-279654155),10535200,2088087260,284463900,1656296294,44568096,270492500,241503200,2087388980,467314400]⟩,⟨[fr465,fr3,fr18,fr7,fr157,fr179,fr194,fr31,fr491,fr378,fr11,fr125,fr32,fr26,fr174,fr178,fr177,fr14,fr154],[3,133626204,31605600,1401943200,133704288,4120403831,41908959,2677961462,47934031,811477500,724509600,6368258664,853391700,563764020,103996884,1725627550,(-838962465),1674768300,4194029040]⟩,⟨[fr465,fr11,fr177,fr31,fr7,fr3,fr211,fr178,fr194,fr496,fr32,fr125,fr18,fr154,fr157,fr378,fr179,fr174,fr96],[8,1932025600,(-2237233240),6837648369,3738515200,356336544,191736124,4569717446,111757224,1407502658,2275711200,16934089073,84281600,11184077440,356544768,2163940000,6649518832,229390993,4466048800]⟩,⟨[fr465,fr14,fr11,fr12,fr19,fr3,fr18,fr456,fr177,fr24,fr178,fr154,fr34,fr17,fr378,fr157,fr200,fr176,fr179],[3,1674768300,724509600,1502278308,6928360908,133626204,31605600,327327091,(-1258052055),2803886400,3406963810,8674273800,548551500,6310147750,811477500,133704288,83817918,1965707220,6355548311]⟩,⟨[fr465,fr378,fr24,fr12,fr18,fr176,fr178,fr456,fr177,fr14,fr157,fr3,fr19,fr200,fr17,fr34,fr11,fr179,fr154],[3,811477500,2803886400,1502278308,31605600,1965707220,3406963810,327327091,(-1258052055),1674768300,133704288,133626204,6928360908,83817918,6310147750,548551500,724509600,6355548311,8674273800]⟩,⟨[fr465,fr24,fr378,fr12,fr26,fr21,fr96,fr456,fr7,fr157,fr31,fr23,fr11,fr179,fr18,fr185,fr103,fr9,fr13],[4,2275711200,1081970000,6220090800,93699575,178168272,2233024400,385382106,731402000,178272384,3126620425,93699575,966012800,1280116868,42140800,3363716900,747229650,18057649,468538675]⟩,⟨[fr465,fr178,fr18,fr13,fr19,fr24,fr202,fr154,fr21,fr10,fr378,fr26,fr31,fr456,fr9,fr11,fr34,fr15,fr203],[1,109118925,10535200,1206166275,689033200,934628800,(-676276983),(-279915250),44542068,279915250,270492500,607272025,695961075,1108669114,27939306,521418450,182850500,44568096,(-558256100)]⟩,⟨[fr465,fr11,fr21,fr26,fr13,fr15,fr178,fr31,fr39,fr185,fr9,fr7,fr378,fr96,fr10,fr12,fr18,fr456,fr206],[16,4285033302,712673088,806069004,14150130996,713089536,1280116868,11601163132,3034281600,7694341694,447028896,2925608000,4327880000,8932097600,420982102,6556469584,168563200,9482885207,2028830949]⟩,⟨[fr465,fr31,fr19,fr24,fr9,fr21,fr10,fr178,fr18,fr231,fr89,fr15,fr153,fr26,fr456,fr378,fr13,fr11,fr34],[3,1807967975,2067099600,2803886400,83817918,133626204,839745750,607272025,31605600,558256100,910744349,133704288,839745750,1821816075,179089793,811477500,2778753075,1564255350,548551500]⟩,⟨[fr465,fr13,fr178,fr153,fr18,fr89,fr31,fr11,fr9,fr19,fr34,fr231,fr24,fr3,fr378,fr456,fr10,fr26,fr15],[3,2778753075,607272025,839745750,31605600,910744349,1807967975,1564255350,83817918,2067099600,548551500,558256100,2803886400,133626204,811477500,312715997,839745750,1821816075,133704288]⟩,⟨[fr465,fr378,fr89,fr9,fr153,fr26,fr24,fr13,fr10,fr456,fr31,fr21,fr231,fr18,fr34,fr15,fr11,fr19,fr178],[3,811477500,910744349,83817918,839745750,1821816075,2803886400,2778753075,839745750,179089793,1807967975,133626204,558256100,31605600,548551500,133704288,1564255350,2067099600,607272025]⟩,⟨[fr465,fr21,fr235,fr10,fr13,fr40,fr34,fr31,fr15,fr11,fr39,fr378,fr153,fr19,fr96,fr18,fr178,fr9,fr456],[3,133626204,1469000449,839745750,956937000,2661561825,548551500,1807967975,133704288,1564255350,1821816075,811477500,839745750,245283525,205767851,31605600,607272025,83817918,4938579389]⟩]
private theorem frk22:FQ.allOk 18 frc22=true:=by decide +kernel
@[reducible] private noncomputable def frc23:List FQ.C:=[⟨[fr467,fr10,fr19,fr456,fr468,fr11,fr13,fr14,fr108,fr34,fr9,fr106,fr109,fr107,fr24,fr89,fr469,fr31,fr104,fr26],[1,279915250,165262360,199344206,270492500,521418450,616924080,558256100,113108577,182850500,27939306,44542068,10535200,130942710,934628800,467201443,44568096,805080000,168185845,672743380]⟩,⟨[fr467,fr11,fr107,fr13,fr24,fr10,fr19,fr89,fr109,fr26,fr14,fr468,fr114,fr106,fr9,fr456,fr168,fr31,fr104,fr34],[1,521418450,130942710,616924080,934628800,279915250,165262360,467201443,10535200,672743380,558256100,270492500,113108577,44542068,27939306,175371821,44568096,805080000,168185845,182850500]⟩,⟨[fr467,fr89,fr14,fr26,fr107,fr34,fr106,fr456,fr19,fr468,fr31,fr10,fr104,fr473,fr119,fr109,fr11,fr24,fr9,fr13],[1,467201443,558256100,672743380,130942710,182850500,44542068,374239916,165262360,270492500,805080000,279915250,168185845,44568096,113108577,10535200,521418450,934628800,27939306,616924080]⟩,⟨[fr467,fr128,fr106,fr104,fr19,fr96,fr9,fr11,fr8,fr31,fr121,fr24,fr456,fr468,fr13,fr14,fr26,fr475,fr34,fr51],[1,10535200,44542068,44542068,1808694200,521948773,27939306,241503200,667376392,137703608,89084136,934628800,133636199,270492500,2754931028,36307327,178168272,44568096,182850500,203493956]⟩,⟨[fr467,fr107,fr8,fr481,fr19,fr26,fr468,fr104,fr31,fr109,fr106,fr96,fr92,fr9,fr7,fr39,fr11,fr13,fr10,fr456],[1,98979530,159815900,44568096,103472480,387211240,270492500,144213460,645264100,10535200,44542068,558256100,833678463,27939306,182850500,189642600,521418450,651023740,279915250,865215974]⟩]
private theorem frk23:FQ.allOk 19 frc23=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem rG32y61:Rules53 .g 32 ⟨1954261800,1954261800,-1835678000,510480600,1006183000,-1516659600,-349069700,0,24184400,0,27595100,170567800,-507260150,0,45380500,21312700,29088900⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 0 ζ y x l t erz ezr ut re h.pay.pos h.so h.b0 h.q.hv.1 h.q.hi h.q.hc
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 0 ζ erz y h.q.hv.1 s01 h.q.he.1 h.q.hX h.q.hc h.q.hv.2 t h.q.hL h.q.hr h.pay.floor um lev h.q.ha
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 0 ζ t s01 um h.q.hL rb lev y ay h.oddLimit h.q.he.2 h.q.hc re s0 h.q.hv.1 h.q.hX h.q.hv.2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 1 ζ h.q.hr h.q.hL lev erz ay h.q.hc y h.q.he.1 h.q.hv.2 h.q.hv.1 ut h.oddLimit s0 t s03 h.q.hX
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 2 ζ h.pay.pole.1 ay lev y h.q.hv.1 ezr erz h.q.hc s03 t h.q.hv.2 h.q.he.2 h.q.hX h.oddLimit re h.q.hL
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 1 ζ lev ez erz h.q.hc t h.pay.pos y az h.q.hX h.q.hv.1 h.pay.pole.1 h.q.hL s03 h.q.he.2 av
   ·rcases step53 e (0) with sb1|sb1
    ·rcases h.noGPay with s2|⟨s2,s21⟩|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 2 ζ h.pay.pole.1 erz un t h.q.hX h.q.hL s03 s2 ezr sb1 y lev h.q.hv.2 h.q.hc ar
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s2 s0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 3 ζ h.pay.pole.1 erz un s03 ezr y lev h.q.hc h.q.hL s2 ay sb1 h.oddLimit t h.q.hX ar
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa2|sa2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 4 ζ t ez s03 y h.q.hi s0 s02 sb1 lev ay h.q.hX h.q.hL h.q.hc sa2 ut re
     ·rcases step53 a (2) with sp3|sp3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 5 ζ h.q.hK s03 t ez h.q.hi lev h.q.hL h.q.hc sb1 h.oddLimit y s0 sp3 h.q.hX sa2 ut
      ·rcases h.noGPay with s4|⟨s4,s41⟩|s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 az lev sb1 h.so h.b0 s4 t ez erz
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 s0 s4
       ·rcases step53 p (88) with sp5|sp5
        ·rcases splitGap53 h.q.hp (by decide) (0) with sg6|sg6
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.hv.1 erz lev sp5 sg6 sp3 t s4 sb1 ez
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 3 ζ erz ez lev y h.q.hc sg6 t sb1 sp3 ut h.q.hv.1 h.q.hX s4 s0 h.q.hL
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 6 ζ sa2 h.q.he.2 sp5 h.q.hi s0 ez lev h.q.hL h.oddLimit h.q.hc ut h.q.hX erz y t
   ·rcases step53 e (0) with sb1|sb1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 7 ζ ezr h.q.hv.2 t sb1 erz h.q.hX h.q.hL ar h.oddLimit y ay lev s03 h.pay.pole.1 h.q.hc un
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa2|sa2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 8 ζ h.q.hc s02 t s03 h.q.hL ez ay re sb1 ut h.q.hi lev s0 sa2 y h.q.hX
     ·rcases step53 a (2) with sp3|sp3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 9 ζ erz ut sb1 lev sp3 h.oddLimit h.q.hX s03 h.q.hv.1 t h.q.hc s0 h.q.hL y ez sa2
      ·rcases h.noGPay with s4|⟨s4,s41⟩|s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 2 sb1 s4 lev erz h.q.hv.1 t h.so ez h.b0 az
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s4 s0
       ·rcases step53 p (88) with sp5|sp5
        ·rcases splitGap53 h.q.hp (by decide) (0) with sg6|sg6
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 3 sp3 sp5 erz lev sg6 sb1 ez t h.q.hv.1 s4
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 10 ζ h.q.hv.1 h.q.hX h.q.hL s0 lev ay ez s03 sp5 y sg6 ut h.q.hc t sb1 h.oddLimit
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 11 ζ s0 t ez h.oddLimit sp5 h.q.hc lev sa2 y erz h.q.hi ut h.q.he.2 h.q.hX h.q.hL
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 4 ζ erz h.q.ha h.q.hc h.q.hX lev h.q.hr h.q.hL h.q.he.2 h.q.hv.2 y h.pay.floor h.q.hv.1 um rb t
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 5 ζ lev y rb t h.q.hL h.pay.floor h.q.hX h.q.hc h.q.hr h.q.ha um h.q.he.2 erz h.q.hv.1 h.q.hv.2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 0 ζ h.q.hX y h.q.he.2 h.q.hv.2 h.so h.q.hi h.b0 ut h.q.hc uv h.q.hL kwz h.pay.pos lev t
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 6 ζ h.q.hK h.q.hL h.q.hi h.q.hc y h.q.he.2 h.q.hX h.pay.pole.1 um h.b0 lev h.pay.pos s0 h.q.hv.2 hg h.so
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 12 ζ h.q.hv.1 h.q.he.2 s0 h.pay.pole.1 h.q.hc y hg h.q.hi lev h.b0 h.q.hL h.pay.pos um h.q.ha h.q.hX h.so t
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 7 ζ h.b0 lev h.so h.q.he.2 s0 h.pay.pos h.q.hi ut h.q.hv.2 y uv ef x h.q.hc hg h.q.hL
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 13 ζ x h.q.he.2 h.pay.pos h.b0 h.so h.q.hc ut s0 y h.q.hL h.q.hv.1 h.q.ha hg av t lev h.q.hi
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 14 ζ h.q.hi h.b0 x h.so y gr um ie lev hw h.q.he.2 h.pay.pole.1 h.q.hL h.pay.floor cm av h.q.hX
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 8 ζ gr y um h.b0 h.q.hX hg h.q.hi t lev h.pay.pole.1 h.q.hv.2 h.pay.pos h.q.hc h.q.he.2 l h.so
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 9 ζ h.q.hL lev h.q.hv.2 h.q.hX gr ut h.q.hi h.so her uv cm h.b0 t y h.pay.pos h.q.he.2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 15 ζ um hg gr h.q.ha h.q.hv.2 y h.q.hL t h.q.he.2 h.pay.floor h.q.hi h.pay.pole.1 lev h.q.hc h.q.hX hw
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 16 ζ y h.q.hX gr hg h.q.hi lev h.q.ha h.pay.floor h.q.he.2 h.pay.pole.1 h.q.hL t um hw h.q.hc h.q.hv.2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 0 ζ h.pay.pole.1 h.q.ha um h.q.he.2 s0 y h.pay.pos h.q.hv.1 lev h.so hg lmu h.q.hi hs t h.q.hc h.b0 xmu
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 17 ζ t hg um h.q.hc h.q.he.2 h.pay.pole.1 xmu h.so lmu h.pay.pos hs h.q.hi s0 h.b0 h.q.hv.2 y lev
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 1 ζ h.q.ha lev s0 t h.b0 h.q.he.2 h.so h.pay.pos h.pay.pole.1 h.q.hv.1 um xmu hs hg y h.q.hi l h.q.hc
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 18 ζ s0 l lev xmu h.q.hi h.q.hc h.pay.pos h.q.he.2 h.so y h.q.hv.2 hs h.pay.pole.1 hg h.b0 um t
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 2 ζ h.pay.pos h.q.hi um xmu s0 h.so h.b0 y lev hg h.q.hv.1 lmu h.q.ha hs h.q.hc h.pay.pole.1 h.q.he.2 t
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 19 ζ t h.q.hc h.so h.pay.pos y um hg s0 h.b0 hs xmu h.q.hv.2 h.q.he.2 lev lmu h.q.hi h.pay.pole.1
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 3 ζ y h.pay.pole.1 h.q.hc h.pay.pos s0 hs um lmu xmu h.q.hv.2 h.q.ha hg h.q.hs re h.q.hi h.q.he.2 lev
    ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 20 ζ h.b0 s1 h.pay.pos lmu lev h.q.hi xmu um hk h.so cm h.pay.pole.1 h.q.he.2 h.q.hv.2 s0 y g
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases h.uCases with s3|⟨s3,s31,s32,s33,s34⟩
       ·rcases step53 e (0) with sb4|sb4
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 10 ζ hk y cm h.q.hs s2 h.q.hr lev sb4 h.pay.pos h.pay.pole.1 s3 s1 h.q.hi g x
        ·rcases step53 w (0) with sp5|sp5
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 11 ζ sp5 s3 hk h.q.hc y g s2 lev x l h.q.hi re h.pay.pos sb4 h.pay.pole.1
         ·rcases splitGap53 h.q.hp (by decide) (0) with sg6|sg6
          ·rcases step53 i (0) with sb7|sb7
           ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 sb7 sg6 sp5 h.q.hv.1 hs h.q.he.2
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 12 ζ sb7 h.b0 h.q.he.2 h.so h.pay.pos s1 re h.pay.pole.1 g s2 lev s3 hk y cm x
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 13 ζ h.pay.pole.1 h.q.he.2 y sg6 s3 lev g s2 h.q.hi h.so hs h.pay.pos s1 x cm h.b0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 14 ζ s3 hs cm h.pay.pos s1 s2 g s34 h.q.he.2 y h.q.hi lev s31 x ur
      ·have s27:=hv s2
       rcases splitGap53 h.q.hp (by decide) (0) with sg3|sg3
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 s27 sg3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 15 ζ x y h.q.hi h.pay.pole.1 s2 lev s1 sg3 h.so cm h.q.he.2 h.b0 h.pay.pos hs s25 g
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 4 ζ h.b0 h.q.ha y s0 h.q.hv.1 av hs g h.so ut h.q.he.2 cm hL lev lmu h.pay.pos xmu h.q.hi
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 21 ζ h.b0 uv lev s0 hs h.q.hv.2 ut h.pay.pos g xmu h.q.hi h.q.he.2 cm re h.so y lmu
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 4 hw t h.so h.q.ha h.q.hv.2 lev hg high.eq h.b0 h.q.hv.1
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 5 t h.q.ha high.eq hw lev h.b0 h.q.hv.2 hg h.q.hv.1 h.so
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 22 ζ h.so h.q.he.2 h.b0 hw lev h.q.hv.1 t h.q.hX um l high.eq hg h.pay.pos h.pay.pole.1 y h.q.hc h.q.ha
   ·rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 23 ζ la h.q.he.2 lev h.b0 h.q.hc y h.q.hi h.pay.pos hg h.q.hL h.so s0 h.q.hv.1 high.eq h.q.hX av t
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 24 ζ h.q.he.2 h.q.hi high.eq la h.q.ha hg h.b0 h.q.hc ut s0 h.q.hX t h.q.hv.1 y h.pay.pos h.q.hL lev
    ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 0 s02 t high.eq hw h.so s01 h.b0 h.q.hi hg lev h.q.he.2
    ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 1 hw lev h.q.hv.2 h.q.hv.1 t s01 high.eq h.q.he.1 h.so h.b0 hg
    ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 2 h.q.hv.2 hw t h.so high.eq h.q.he.1 hg lev h.q.hv.1 s01 h.b0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 25 ζ hg h.q.hX h.q.hv.1 ut h.q.hc l y high.eq av h.pay.pos lev h.so h.q.ha h.q.hi h.b0 t h.q.he.2
   ·rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 26 ζ av hg h.q.hi high.eq h.q.he.2 h.so x h.q.hv.1 h.q.hc h.pay.pos h.q.hL lev y s0 la t h.b0
    ·rcases step53 e (0) with sb1|sb1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 27 ζ h.b0 y hg sb1 h.q.hc x h.pay.pos h.q.hi h.so um h.q.hL h.pay.pole.1 high.eq h.q.ha t lev h.q.hv.1
     ·rcases splitGap53 h.q.hp (by decide) (10) with sg2|sg2
      ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 3 h.q.hv.1 hg high.eq h.b0 t h.q.ha sg2 h.q.hv.2 h.so lev h.q.he.2
      ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 16 ζ cm h.q.hL ut y h.q.he.2 s3 g x s0 lev h.so sg2 h.b0 h.pay.pos t h.q.hi
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 28 ζ t h.q.hi h.pay.pos y lev hg h.q.he.2 high.eq s31 h.b0 cm s3 x h.pay.pole.1 s35 h.so h.q.hL
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 29 ζ y h.q.hi t high.eq s01 h.q.hc hg h.pay.pos h.q.hL h.q.he.2 um h.so lev h.pay.pole.1 s02 x h.b0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 30 ζ h.so hg h.q.he.2 s01 h.pay.pos h.q.hv.1 s0 y lev h.q.hc t h.b0 h.q.hL ie ut high.eq x
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 31 ζ lev high.eq h.q.hv.1 h.q.hL s0 h.pay.pos ut h.b0 s01 hg h.q.he.2 y h.q.hc ie h.so x t
   ·rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 0 ζ h.pay.floor s01 lev t l av h.pay.pos lm g h.q.hX s1 h.q.hc h.q.ha h.q.he.2 high.eq y
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 s14 s0
    ·rcases step53 p (53) with sp1|sp1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 1 ζ s01 t ie high.eq h.q.hX h.q.hv.1 h.q.hc l lev s0 sp1 s03 h.q.he.2 y ut g
     ·rcases step53 e (0) with sb2|sb2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 17 ζ high.w5 h.q.hv.1 h.q.hX h.q.hc ut sb2 t sp1 s0 high.w2 y h.q.hi g lev l
      ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·rcases step53 i (0) with sb4|sb4
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 2 ζ g h.q.hX h.q.hc ut sb4 s3 t y l s03 lev s02 sb2 high.eq s0 h.q.ha
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 3 ζ g h.q.ha t ut h.q.hX s3 l s0 h.q.he.2 lm y h.q.hc sp1 sb4 high.eq lev
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 4 ζ h.q.hc high.eq s35 sp1 lev h.q.he.2 h.q.hi g t s3 y h.q.hX s31 h.pay.pole.1 high.w2 l
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 e (0) with sb2|sb2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi s01 sb2 s1
      ·rcases splitGap53 h.q.hp (by decide) (10) with sg3|sg3
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.he.2 h.q.ha lm s01 sg3 lev hg s1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 5 ζ s0 g lev s1 ut t sg3 s03 h.q.he.2 high.w5 h.q.hX h.q.hc h.q.hi y l high.eq
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 high.w2 s1 h.q.he.2 s11 s02 h.q.hi
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 6 ζ h.q.hX lev h.q.he.1 l h.pay.pole.1 um h.q.hv.2 lm h.q.hc s03 g high.eq y t s01 h.q.hi
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 7 ζ s01 h.q.hi t h.q.he.1 y h.pay.pole.1 g h.q.hc l um h.q.hX h.q.hv.2 lm s03 lev high.eq
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 8 ζ h.q.hv.2 y7 h.q.he.2 high.eq t s01 lm h.q.hX high.w2 h.q.hi g h.q.hL lev cm av h.pay.floor
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 9 ζ cm ut high.w5 high.w2 h.q.hL high.eq y7 g s0 lev h.q.hX h.q.hv.1 h.q.he.2 s03 t h.q.hi
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 10 ζ s0 cm ut t high.w5 g s03 h.q.hL high.w2 high.eq h.q.hX h.q.hv.2 y7 lev h.q.he.2 h.q.hi
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 11 ζ lm cm h.q.he.2 h.q.hL h.q.hX s01 lev high.w5 g s0 h.q.hv.1 ut y7 s03 ie t
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 12 ζ lev h.q.he.2 s03 h.q.hL cm high.w5 t lm g s01 h.q.hX y7 ut h.q.hv.1 ie s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 13 ζ y h.q.hX cm h.q.hv.2 g uv ut lm high.eq lev h.q.he.2 h.q.hL ge8 h.q.hv.1 high.w2 h.pay.floor
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0x|⟨s0x,s0x2⟩|s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 14 ζ high.eq h.pay.pole.1 h.q.hv.1 h.q.hi g lev h.pay.pos y cg h.q.he.2 s0x h.q.hL um h.so h.q.ha h.b0 h.q.hX
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 15 ζ h.q.hX y high.eq h.q.he.2 lev h.q.ha s0x2 h.so h.pay.pos um s0x cg h.pay.pole.1 h.b0 h.q.hv.1 g h.q.hi
   ·rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 e (0) with sb2|sb2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 16 ζ high.w2 h.q.hi high.eq h.q.hX y lev h.pay.pos sb2 av lm h.q.hL s01 s1 cg g s0x
      ·rcases splitGap53 h.q.hp (by decide) (20) with sg3|sg3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 17 ζ y s0x h.pay.pos lm s01 high.w2 h.q.hL h.q.hi h.q.hX h.q.ha cm lev h.q.he.2 sg3 av h.q.hv.1
       ·rcases h.uCases with s4|⟨s4,s41,s42,s43,s44⟩
        ·rcases splitGap53 h.q.hp (by decide) (21) with sg5|sg5
         ·rcases splitGap53 h.modT (by decide) (1) with st6|st6
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 18 ζ h.q.hX high.eq cg y h.q.he.2 g s4 s0x s01 h.q.hv.2 h.q.hL sg3 s1 lev st6 lm
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 19 ζ s4 h.q.hi g lev sg3 h.q.he.2 h.q.hL s0x cg s1 high.eq lm st6 h.pay.pos h.q.hX y
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 20 ζ sg5 s4 h.q.he.2 high.eq h.q.hL h.pay.pos s01 h.q.hi cg lev h.q.hX s1 y high.w5 g s0x
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 21 ζ high.w5 cg s01 h.q.hi lm h.q.hL y g s42 s1 h.pay.pos h.q.he.2 lev s0x h.q.hX um
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s0 s14
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 e (0) with sb2|sb2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 22 ζ h.q.ha high.eq h.q.hX s0 cg s01 sb2 h.q.hi lev s03 ut y s1 g s0x h.q.hL
      ·rcases splitGap53 h.q.hp (by decide) (20) with sg3|sg3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 23 ζ s0 h.q.he.2 y h.q.hX lev h.q.hv.2 h.q.hv.1 ut s03 h.q.hL sg3 h.q.ha cm high.w2 s0x lm
       ·rcases step53 p (34) with sp4|sp4
        ·rcases step53 i (0) with sb5|sb5
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 24 ζ sp4 s03 y h.q.hv.1 sb2 s02 sb5 s0 g ut h.q.hX h.q.hL cg lev s0x high.eq
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 25 ζ sg3 s1 h.q.hX y h.pay.pos s0x cg h.q.he.2 h.q.hL s0 sb5 g high.eq ut s01 lev
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 26 ζ s0 h.q.hX s02 sb2 y lev high.eq h.q.hL s1 s0x h.q.hi ut sp4 cg h.q.ha g
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 27 ζ lev s0x cg s03 h.q.he.2 y h.q.hX s15 s1 h.pay.pole.1 h.q.hi high.w2 high.eq g s11 h.q.hL
    ·rcases step53 e (0) with sb1|sb1
     ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 sb1 h.q.hi h.q.hv.2 s01
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 h.q.hp (by decide) (20) with sg3|sg3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 28 ζ h.q.hX s0x s03 sg3 s0 h.q.ha y lev h.q.hL h.q.he.2 cm h.q.hv.2 lm ut high.w5 s2
       ·rcases splitGap53 h.q.hp (by decide) (21) with sg4|sg4
        ·rcases step53 p (34) with sp5|sp5
         ·rcases step53 a (0) with sp6|sp6
          ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 4 s02 sp6 s0x s03 s2 sp5 lev sb1 g high.eq sg3
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 sp6 s01 lev sg4 lm h.q.he.2 g s2
         ·rcases step53 a (0) with sp6|sp6
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 29 ζ lev sp6 cg y sg3 s2 h.q.hL h.q.hX high.eq s0x g ut sp5 sb1 s0 h.q.hi
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.he.2 lev g s01 sg4 s2 lm sp6
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 18 ζ s0x h.q.hX y h.pay.pos ut g cg s0 h.q.he.2 h.q.hL sg4 lev s2 high.w5 h.q.hi
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 s02 s21 h.q.he.2 h.q.hi s2 high.w2
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 30 ζ lev ut ie cg h.q.hL h.q.ha lm h.q.hX g h.q.hi y high.eq s0 h.q.he.2 s0x s03
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 31 ζ s0 ie cg s0x lev h.q.ha high.eq h.q.hL h.q.he.2 y lm ut g s03 h.q.hi h.q.hX
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0x|⟨s0x,s0x2,s0x3⟩|s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 0 ζ h.b0 h.pay.pos lev y g h.q.hX h.q.ha h.pay.pole.1 high.eq s0x cg h.q.hL h.so h.q.hv.1 um h.q.hi h.q.he.2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 1 ζ g h.q.hX lm y h.pay.pole.1 high.eq h.b0 s0x s0x2 lev h.q.hi cg ut h.pay.pos av h.q.he.2 la
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 2 ζ h.q.he.2 un h.q.hX h.q.hL s0x h.pay.floor h.pay.pole.1 lev y high.eq g av h.q.hi h.q.hc h.q.hv.2 high.w5
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 3 ζ h.pay.pos h.q.he.2 h.q.hL ut um h.q.hX h.so h.q.hv.2 h.b0 h.q.ha y g lev lm h.q.hi high.w2 cg

theorem rE64y61 {P:ℤ} (hp:64≤P):EvenRules53 P ⟨3187124529,2864833791,-3672172515,1070463536,1149485084,-440409474,-1300853990,52693436,381760859,0,29245924,66593449,0,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 0 ζ ezr yn h.pay.pos h.pay.pole.1 h.q.hr h.so h.b0 h.q.hi erz un h.q.he.1 h.q.hc
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 1 ζ un h.q.hr erz h.pay.pos h.so h.q.hc h.q.hi h.b0 yn ezr h.pay.pole.1 h.q.he.1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 2 ζ erz ezr h.so un h.q.hr yn h.q.he.1 h.pay.pole.1 h.q.hc h.b0 h.pay.pos h.q.hi
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 e (0) with sb0|sb0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 3 ζ un hw h.q.hc ie h.pay.pos h.b0 h.pay.pole.1 sb0 yn h.so h.q.hr h.q.hi
  ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with sd1|sd1
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 1 ζ re h.q.hc h.so h.pay.pole.1 un h.pay.pos h.q.hi h.b0 sd1 sb0 yn s2
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-1) with sd3|sd3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 2 ζ h.pay.pole.1 h.so h.q.hi h.q.he.2 yn lev h.q.hc un h.pay.pos s22 sd3 h.b0 s2
     ·rcases step53 w (-1) with sp4|sp4
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 3 ζ yn un sd3 h.bi h.pay.pole.1 s22 h.pay.pos h.q.hc sp4 h.q.hi s2 h.q.he.2
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 4 ζ s2 h.b0 yn sp4 un h.pay.pos h.so sd1 h.q.hv.2 h.q.hc h.q.he.2 h.pay.pole.1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 5 ζ h.q.hc h.so rb h.pay.floor h.q.hi sd1 lev h.q.ha hw h.q.hv.2 h.q.hs yn h.q.he.2 h.pay.pole.1
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases evenDelta53 h.q.hH hb0 with s0|s0|s0
  ·rcases step53 e (0) with sb1|sb1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 1 ζ yn lev sb1 h.pay.pos h.so high.eq h.q.hi un h.pay.pole.1 s0 av h.b0 h.q.hc h.q.hv.1 hg
   ·rcases splitGap53 h.q.hp (by decide) (25) with sg2|sg2
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 2 ζ yn sg2 h.so h.pay.pos h.q.hc h.b0 hg la h.q.hv.1 lev h.pay.pole.1 high.eq un s0 h.q.he.2
    ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh3|sh3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 6 ζ h.q.hv.2 h.q.hc sh3 sb1 h.b0 h.so sg2 h.pay.pole.1 yn s0 un h.q.hi h.pay.pos
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 3 ζ s0 h.q.he.2 un h.q.hv.1 high.eq h.pay.pole.1 hg sh3 h.q.hc h.so h.pay.pos yn h.q.hi la h.b0
  ·rcases h.mains60 high.toHigh53 with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     rcases h.fix with s3|⟨s3,s31,s32⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 s3 s1
     ·rcases splitGap53 h.q.hp (by decide) (21) with sg4|sg4
      ·rcases splitGap53 h.q.hp (by decide) (20) with sg5|sg5
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 lm h.q.ha sg5 h.q.hv.2 h.q.he.2 h.q.hv.1 lev hg
       ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh6|sh6
        ·rcases step53 e (0) with sb7|sb7
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 hg h.q.hv.2 h.q.ha h.q.hv.1 sg4 sb7 lev lm
         ·rcases step53 i (0) with sb8|sb8
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 4 ζ sg4 lm s2c h.bi high.eq lev h.pay.floor sb8 s0 s11 cm sb7 s31 yn un
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa9|sa9
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 5 ζ cm sb7 s11 sh6 s0 un sa9 ay s31 high.eq h.bi sb8 sg5 h.pay.floor s2c
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 lev lm sa9 ya sg4 h.q.hv.2 h.q.he.2 hg h.q.hv.1
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 lm h.q.ha h.q.he.2 h.q.hv.2 sg4 sh6 hg
      ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh5|sh5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa6|sa6
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 6 ζ h.bi h.pay.floor sh5 ay high.eq sg4 h.q.hi s11 h.q.he.1 un sa6 s0 s31 cm s2c
        ·rcases splitGap53 h.modT (by decide) (5) with st7|st7
         ·rcases h.uCases with s8|⟨s8,s81,s82,s83,s84⟩
          ·rcases splitGap53 h.q.hp (by decide) (22) with sg9|sg9
           ·rcases step53 e (0) with sb10|sb10
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 7 ζ sa6 sg9 st7 s0 h.bi lev ie cm lm s2c high.eq s11 s8 s31 sb10
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 8 ζ high.eq s0 h.bi ay cm s11 h.q.hv.2 sg4 sb10 st7 s2c s8 sh5 s31 high.w5
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 9 ζ ay h.q.he.1 h.pay.floor s2c cm sh5 high.w5 s11 h.bi ie sg9 s0 s31 un high.eq
          ·rcases splitGap53 h.q.hp (by decide) (22) with sg9|sg9
           ·rcases step53 e (0) with sb10|sb10
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 6 ie lev lm sg9 hg s82 h.q.hv.1 sb10
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 10 ζ high.eq s8 h.bi sb10 high.w5 cm h.pay.floor s11 sg4 s31 ay s0 h.q.hv.2 s2c sh5
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 11 ζ high.eq h.pay.floor s0 sh5 ie s8 sg9 s31 ay cm h.q.he.1 h.bi s11 s2c high.w5
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 12 ζ sh5 s2c h.pay.floor sg4 high.eq s0 h.bi ie cm high.w5 s31 h.q.he.1 st7 un ay
       ·rcases step53 e (0) with sb6|sb6
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 13 ζ sb6 ie lm sh5 cm h.pay.floor s31 high.eq un ay s11 s0 h.bi s2c high.w5
        ·rcases step53 i (0) with sb7|sb7
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 14 ζ s11 h.pay.floor s0 sh5 s2c sb6 ay cm h.bi high.eq sb7 un high.w5 s31 lm
         ·rcases splitGap53 h.q.hp (by decide) (26) with sg8|sg8
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 15 ζ h.bi sg8 yn lm s31 s2c h.pay.floor s11 high.eq s0 h.q.hv.2 cm un sh5 sb6
          ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (5) with sh9|sh9
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with sa10|sa10
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 16 ζ sb6 sh9 sg8 un h.bi sb7 sa10 h.pay.floor s31 cm high.eq s2c s11 ay s0
            ·rcases step53 b (0) with sb11|sb11
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 17 ζ sh9 high.w5 high.eq cm sb6 sb11 sa10 sg8 s31 h.pay.floor s2c un h.q.hv.2 s0 s11
             ·rcases splitGap53 h.modT (by decide) (6) with st12|st12
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 18 ζ st12 sa10 cm sh9 h.pay.floor s2c sg8 h.bi h.q.hv.2 s11 high.w5 high.eq s31 s0 sb6
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 19 ζ h.q.hv.2 sh9 cm high.w5 s0 sb6 sg8 h.pay.floor s2c un sa10 s31 h.bi st12 high.eq
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 20 ζ h.q.hv.2 high.eq lm cm h.bi s2c sh9 s11 s0 s31 h.pay.floor high.w5 sb6 ay un
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 21 ζ h.q.hv.1 h.q.hi h.q.he.2 un high.eq yn s21 s0 h.pay.pos h.b0 h.so s1 h.q.ha lev s2
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 22 ζ h.q.hi h.q.hv.1 h.q.he.2 yn lev s0 h.q.ha s1 s21 s2 un h.b0 h.so high.eq h.pay.pos
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 23 ζ h.b0 s1 h.q.hv.1 h.so cm un h.pay.pos high.w2 lev high.w5 h.q.he.2 yn s21 h.q.hi
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 24 ζ cm lm s11 h.bi s3 s2c h.pay.pole.1 lev high.eq un h.q.hi s13 ay h.q.he.2 s0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 25 ζ high.w2 high.eq h.q.he.2 lev yn h.q.hi h.bi h.pay.pole.1 s2c s3 s13 cm s0 un s31
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 26 ζ h.so s2 h.q.ha yn high.eq h.q.hi s0 h.pay.pos s21 lev h.q.hv.1 h.q.he.2 un h.pay.pole.1 h.b0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 27 ζ s0 h.so la high.eq h.pay.pole.1 s21 un h.q.he.2 yn h.b0 h.q.hv.1 h.q.hi s2 h.pay.pos lev
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 28 ζ lev h.q.he.2 yn s21 high.w2 h.q.hi h.so h.q.hv.1 h.b0 h.pay.pole.1 high.w5 cm h.pay.pos un
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e (0) with sb4|sb4
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 s3 sb4 h.q.hi s11
      ·rcases splitGap53 h.q.hp (by decide) (21) with sg5|sg5
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 29 ζ h.q.he.2 un h.bi s2c s0 s3 h.pay.pole.1 cm high.eq yn lev s13 h.q.hv.2 lm sg5
       ·rcases step53 i (0) with sb6|sb6
        ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh7|sh7
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with sa8|sa8
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 30 ζ h.q.hi sg5 s3 s0 sa8 h.pay.pole.1 sh7 sb4 cm s13 high.eq ay s2c un h.bi
          ·rcases step53 a (4) with sp9|sp9
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 31 ζ s2c h.pay.pole.1 s13 sh7 s0 un s3 high.eq h.q.hi sb4 h.bi cm sg5 sp9 sa8
           ·rcases splitGap53 h.q.hp (by decide) (22) with sg10|sg10
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 hg lm sp9 sg10 lev sb6 h.q.he.2
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 0 ζ s2c un s3 s13 sg10 sb4 high.w5 ay h.pay.pole.1 s0 cm sb6 high.eq h.bi sh7
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 1 ζ s3 s13 h.pay.pole.1 sb4 cm h.bi high.w5 s2c s0 ay sb6 high.eq sh7 un lm
        ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 h.q.he.2 s3 sb6 s11
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 high.w2 s3 h.q.hi h.q.he.2 s31 s12
    ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 5 h.so h.q.hi hw s11 s12 h.b0 h.q.he.2 high.eq s0 s2 lev
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 2 ζ h.q.ha h.q.he.2 h.b0 ay h.pay.pos h.pay.pole.1 h.q.hc s0 high.eq h.q.hi s2 lev h.q.hv.1 h.so un
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 3 ζ yn h.q.hv.1 h.so cm h.b0 high.w2 h.pay.pos h.q.he.2 s21 lev un h.q.hi high.w5 h.pay.pole.1
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 4 ζ lm lev ay cm s2c high.eq ie h.bi h.pay.pole.1 h.q.he.2 s13 high.w5 h.q.hi un s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 6 h.q.hv.1 hw h.b0 ie s11 h.so s0 h.q.he.2 lev high.eq s2
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 5 ζ lm hg ay s11 lev h.q.hi h.b0 s12 ie h.pay.pos h.pay.pole.1 high.w5 un h.so s21
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 6 ζ high.w5 h.q.hi lm h.so h.b0 ay s21 lev h.pay.pole.1 un s11 h.pay.pos ie cm h.q.he.2
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 7 ζ s0 s13 lev ay h.q.hi high.w5 s2c un h.bi high.eq ie h.pay.pole.1 cm lm h.q.he.2
    ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 7 s11 h.so lev hw s2 h.q.hv.1 h.q.he.2 high.eq ie h.b0 s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 8 ζ ay un high.w5 s11 lm h.pay.pos h.pay.pole.1 h.so h.b0 s21 ie hg lev h.q.hi s12
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 9 ζ lev h.pay.pole.1 h.q.hi h.b0 lm s11 h.q.he.2 s21 high.w5 h.pay.pos ie un ay cm h.so
  ·rcases h.mains60 high.toHigh53 with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 10 ζ h.q.ha un yn cm h.pay.floor lev h.q.hv.2 s2c s11 high.w5 s0 h.q.he.1 high.w2 h.bi h.q.hi
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 11 ζ h.so s1 h.q.he.2 ay s21 h.pay.floor s2 high.w5 h.q.hv.2 un h.q.hv.1 h.b0 high.w2 lev high.eq
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 12 ζ un h.so la h.pay.pos s1 yn h.q.he.2 cm h.b0 high.eq s2 lm lev high.w2 h.q.hi
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 13 ζ lev s1 s21 h.q.he.2 yn h.q.hi h.q.hv.1 high.w2 h.pay.pos cm un h.so high.w5 h.b0
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 14 ζ ie h.so un high.w5 yn s2c h.pay.pole.1 h.q.hi lev h.b0 h.q.he.2 cm h.q.ha s0 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 15 ζ high.w2 h.q.hv.1 h.pay.pole.1 h.so ay high.w5 h.q.he.2 h.b0 ie h.pay.floor s2 un s21 lev high.eq
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 16 ζ un yn high.eq cm la h.pay.pos lm s2 h.so h.b0 h.q.ha lev s3 h.q.hi h.pay.pole.1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 17 ζ high.w2 un h.q.he.2 cm s3 s2 h.q.hi h.pay.pos yn h.b0 s31 lev h.so high.eq h.pay.pole.1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 18 ζ s21 yn h.so cm h.b0 high.w5 un lev high.w2 h.q.he.2 h.pay.pole.1 h.q.hi h.pay.pos h.q.hv.1
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 19 ζ h.pay.pos s2c high.w2 un lev high.w5 h.q.he.1 s13 s0 ay cm h.pay.pole.1 h.q.hv.2 h.bi h.q.hi
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 20 ζ high.w2 h.pay.floor high.eq high.w5 h.q.hv.2 h.pay.pole.1 un h.so lev h.q.he.2 s2 ay h.b0 h.q.hv.1 s21
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 21 ζ lev h.q.hi cm yn lm s3 s11 un h.pay.pos s2 la high.eq h.so h.pay.pole.1 h.b0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 h.q.he.2 s3 h.q.hi s12 high.w2 s31
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 22 ζ h.b0 h.pay.pos s21 h.pay.pole.1 cm high.w2 h.q.hv.1 h.so lev ay un high.w5 s12 h.q.he.2 h.q.hi
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 23 ζ s13 ay high.w5 h.bi s0 h.q.hi lev cm lm h.pay.pole.1 ie h.q.he.2 s11 s2c un
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 24 ζ s21 lev un h.q.hi lm s2 h.b0 h.q.hv.2 h.pay.pole.1 h.q.he.2 high.eq h.q.ha h.pay.pos h.so ay
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 25 ζ ay s11 ie un h.so lm s12 h.q.hi lev s0 high.w5 h.b0 h.pay.pos h.pay.pole.1 s21
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 26 ζ h.pay.pole.1 ay s21 h.q.he.2 h.pay.pos s11 cm h.q.hi h.b0 ie h.so un lev lm high.w5
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 27 ζ un s11 s13 s0 s2c cm ay lm h.bi high.w5 ie h.pay.pole.1 h.q.he.2 lev h.q.hi
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 28 ζ lev h.q.hv.2 s2 s11 h.q.hi lm ay un h.b0 h.pay.pos s21 h.so h.pay.pole.1 high.eq h.q.he.1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 29 ζ s21 h.q.hi lm h.b0 lev h.pay.pos h.pay.pole.1 un h.so ie high.w5 s11 s0 s12 ay
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 30 ζ h.pay.pos high.w5 h.q.hv.2 h.b0 h.q.hi lev lm ay s21 h.q.he.1 un cm h.so s11 h.pay.pole.1

theorem rA32y61:Rules53 .a 32 ⟨1991208300,1352062800,-1824021700,587310200,919761900,-1106455900,-51866600,0,517420400,2613526000,29600000,157659500,-878363050,248362800,64365900,0,41393300⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 7 ζ un h.pay.pole.1 y ezr h.bi h.q.hc h.cz h.pay.pos l h.so erz t re h.q.hi
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 31 ζ h.pay.pos re h.so l un ezr h.pay.pole.1 y h.bi erz lev h.q.hi t h.q.hc qz
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 19 ζ erz h.bi h.q.hr ezr lev h.cz h.q.he.1 az h.pay.floor h.q.hv.2 y t s01 h.q.hv.1 h.q.hc h.q.hL
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 4 ζ h.oddLimit y h.q.he.2 ay h.q.hv.2 h.q.hv.1 h.cz s01 h.q.hL lev t re rb s0 um h.q.hc h.bi
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 5 ζ h.q.hL h.cz y h.oddLimit t lev erz s0 h.q.hv.2 ut h.q.hr h.q.hv.1 s03 h.bi h.q.hc ay h.q.he.1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 6 ζ lev ay h.q.hr t h.cz h.pay.pole.1 y re h.q.hv.2 s03 ezr h.oddLimit erz h.q.hL h.q.hc h.q.hv.1 h.bi
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 20 ζ t s03 h.q.hL h.cz h.q.ha h.bi y s0 h.q.hv.2 h.q.he.1 az ut h.q.hv.1 lev erz h.q.hc
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·rcases step53 w (0) with sp2|sp2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 21 ζ sp2 h.q.hr h.q.hc y h.q.hv.1 lev h.q.hv.2 h.cz s03 h.q.he.1 s1 um h.pay.pole.1 t h.bi h.q.hL
     ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 22 ζ ez s3 sp2 s03 t y h.cz h.bi s0 h.q.hL h.q.hv.2 h.q.hc erz ut lev ar
      ·obtain ⟨s36,s37,s38,_⟩:=hz.hv s3
       exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 sp2 s38
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 s0 s1
    ·rcases h.neg hz with s2|⟨s2,s21⟩
     ·rcases step53 e (0) with sb3|sb3
      ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
       ·rcases step53 i (0) with sb5|sb5
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 7 ζ sb3 s0 y s2 ut s03 h.q.hL h.q.hr h.q.hc h.bi ay h.oddLimit h.cz s4 t sb5 lev
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa6|sa6
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 8 ζ h.q.hL h.q.hc s0 t sb3 ay ut sb5 s2 h.bi h.cz sa6 lev y s03 s4 h.q.hr
         ·rcases step53 w (0) with sp7|sp7
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 9 ζ h.cz h.q.hL h.q.hc s0 lev s1 sb3 sp7 s4 h.bi h.q.hr sa6 ya y sb5 t ut
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 23 ζ sb3 sp7 y s03 ar s4 h.q.hv.2 h.q.hr t ut h.cz h.q.hL h.bi h.q.hc s0 lev
       ·obtain ⟨s46,s47,s48,_⟩:=hz.hv s4
        exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 24 ζ t sb3 lev s4 h.pay.pole.1 h.bi s45 s03 y s2 h.q.hc s47 h.q.hi h.cz h.q.hL s41
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 25 ζ s1 t s0 lev ez ut re h.q.hc y sb3 h.cz h.q.hv.1 h.bi s03 erz h.q.hL
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 26 ζ s1 av ezr lev un h.cz h.q.hL h.q.hr h.q.hi h.pay.pole.1 re s2 t h.q.hc y h.bi
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 27 ζ ezr h.cz s1 un h.bi h.pay.pole.1 h.q.he.1 ez h.q.hL y ar erz lev t h.q.hc s03
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 s0 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 28 ζ ezr h.q.he.1 un h.q.hc ez s03 t erz h.cz h.pay.pole.1 ar h.q.hL h.bi s1 y lev
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 29 ζ h.bi rb h.q.hv.1 um h.q.hr erz h.q.ha h.q.hL h.q.hc lev h.q.hv.2 t qz h.pay.floor y h.q.he.1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 30 ζ h.bi h.q.hv.1 h.q.hL t h.cz h.q.hc rb h.q.he.1 h.q.hr h.pay.floor erz lev h.q.ha y um h.q.hv.2
  ·have hkw:1≤k+w+i+(1-e):=by obtain ⟨m,hm⟩:=h.hd;have:=h.q.hp;have:=h.q.hi;have:=h.q.he;have:=h.q.hv.1;omega
   rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases h.uCases with s2|⟨s2,s21,s22,s23,s24⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 0 ζ h.so s0 lev h.cz h.bi h.q.hv.2 s2 s1 h.q.hc h.pay.pos h.q.hL hkw h.q.he.2 t y
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 31 ζ h.q.hv.2 hkw h.pay.pos t s22 s01 s1 um h.bi h.q.hc h.q.hL s24 h.cz ez y lev
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 s14 s0
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases step53 e (0) with sb2|sb2
     ·rcases step53 i (0) with sb3|sb3
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 1 ζ kwz sb3 y h.q.hL t ut h.q.hK s1 h.pay.pos h.bi h.q.hc s0 h.cz sb2 lev
      ·rcases h.neg hz with s4|⟨s4,s41⟩
       ·rcases splitGap53 h.q.hp (by decide) (3) with sg5|sg5
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 7 s4 lev h.q.hv.1 h.q.hv.2 h.q.hK sb2 t sg5
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 2 ζ y ut sb3 h.q.hL s1 h.q.hK s0 h.cz h.bi lev h.q.hc h.q.hs h.pay.pos sg5 sb2
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 3 ζ sb2 h.pay.pos h.q.hL y h.cz um h.q.hc s4 t s1 h.bi sb3 lev h.pay.pole.1 s41
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa3|sa3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 10 ζ ez sb2 ay h.q.hL y lev h.q.hc s01 h.pay.pos hkw ut h.cz sa3 h.bi t s1 s0
      ·rcases step53 w (0) with sp4|sp4
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 4 ζ sp4 h.bi h.q.hv.2 ut y lev sb2 s0 h.pay.pos h.q.hc hkw s1 h.q.hL t h.cz
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 5 ζ h.q.hv.2 s0 t h.q.hc ut h.cz y h.q.hL h.pay.pos lev h.q.he.2 h.q.hv.1 sp4 h.b0 h.so
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     rcases h.neg hz with s2|⟨s2,s21⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 5 s01 s11 h.so h.b0 s1 h.q.hv.2 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 6 ζ h.q.hL s21 s1 s16 y kz h.q.hi h.bi t h.pay.pole.1 h.q.hc h.cz lev h.pay.pos s15
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 0 ζ h.q.hi ut h.q.hc h.bi h.q.ha h.q.hL ez s0 h.pay.pos lev h.cz t s01 az y h.so
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 1 ζ ez h.pay.pos t un h.pay.pole.1 h.q.hc h.cz h.q.hL h.q.he.1 az lev h.q.hi h.bi s01 y av
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 2 ζ h.q.hc h.bi av h.q.hi h.q.hL un lev y az h.cz s01 h.pay.pos h.pay.pole.1 t h.q.he.1 ez
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 3 ζ un h.pay.pos h.q.he.1 h.cz h.q.hi t h.bi ez y az lev h.q.hc s01 h.q.hL av h.pay.pole.1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 4 ζ s03 h.q.hc lev h.cz h.pay.pole.1 t h.so s01 h.q.he.2 h.bi um y h.q.hv.1 h.q.hv.2 h.q.ha h.q.hL
  ·have hkw:1≤k+w+i+(1-e):=by obtain ⟨m,hm⟩:=h.hd;have:=h.q.hp;have:=h.q.hi;have:=h.q.he;have:=h.q.hv.1;omega
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 7 ζ qz h.so um h.pay.pole.1 h.bi h.pay.pos kwz lev y h.q.hL h.q.he.2 h.q.hi t h.q.hc h.q.hv.2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 8 ζ lev h.pay.pos h.bi kwz h.cz h.q.hL h.pay.pole.1 h.q.hc h.q.he.2 h.q.hv.2 um h.q.hi y h.so t
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 5 ζ h.q.hc h.cz h.q.hK h.bi um hg h.q.hL lev h.pay.pole.1 y h.so h.q.he.1 s0 h.q.hi h.pay.pos h.q.hv.2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 11 ζ h.q.hv.2 h.q.ha h.pay.pos h.so h.q.hc h.q.hL h.q.hi h.bi t h.pay.pole.1 hg s0 h.q.he.1 h.cz y lev um
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 6 ζ h.pay.pole.1 h.so hg h.pay.pos y h.bi um s0 h.q.he.1 lev t h.cz h.q.hc ie h.q.hL h.q.hi
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 12 ζ h.cz h.q.hL j h.pay.pos ut h.q.he.1 h.q.hi h.q.hv.1 av h.q.ha hg h.bi h.so y lev s0 h.q.hc
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 7 ζ gr t uv h.bi h.q.hc h.q.hv.2 y ut h.so h.cz l h.q.he.1 lev h.pay.pos hg h.q.hi
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 13 ζ h.pay.pole.1 h.q.hL h.q.ha h.q.hv.2 um lev h.so h.cz h.q.hc h.q.hi h.q.he.1 gr h.pay.floor y hw h.bi t
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 5 ζ h.q.he.1 h.bi ie h.so h.q.ha h.q.hi h.pay.pole.1 h.cz hs hg s0 t h.q.hc um h.pay.pos lev y lmu
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 14 ζ h.cz h.q.hv.2 s0 h.so h.pay.pole.1 h.q.hc lmu h.q.hK h.pay.pos lev h.bi y h.q.hi t hg h.q.he.1 um
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 6 ζ h.so t h.pay.pole.1 lmu h.pay.pos hg lev h.q.hv.2 h.bi h.q.hc y um hs h.cz s0 h.q.hi h.q.ha h.q.he.1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 15 ζ h.pay.pos um lmu lev h.pay.pole.1 y h.q.hc h.q.hi h.q.hv.2 h.bi s0 h.cz h.q.he.1 h.so t hg h.q.hK
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 7 ζ um t hg y ie h.pay.pole.1 lmu h.q.he.1 h.bi h.cz h.so hs h.q.hi h.q.ha lev s0 h.q.hc h.pay.pos
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 16 ζ h.q.he.1 t lev h.q.hv.2 h.pay.pos lmu hk y h.q.hc h.bi hg h.so um h.q.hi h.cz h.pay.pole.1 s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 8 ζ lev h.cz uk ur h.q.hr l h.pay.pos re h.bi ie h.so g cm y ut h.q.hi
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 8 ζ h.bi h.cz re h.q.he.1 cm av h.q.ha lev lmu s0 y h.so g h.pay.pos ie ut hs h.q.hi
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 17 ζ ie y lmu h.q.hK h.pay.pos s1 h.q.hi lev s0 ut h.bi g cm h.q.he.2 um h.so h.cz
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
      exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 lev cm s2c g
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 18 ζ s21 h.bi um h.q.hr h.so h.q.hv.2 h.q.hK s0 h.pay.pole.1 h.cz lev y h.pay.pos h.q.he.1 g s1 h.q.hi
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 19 ζ s0 h.pay.pos h.cz lev s21 uk h.q.hi s1 ut h.bi s2 re ie y h.so h.q.hr ur
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 20 ζ h.q.hr um h.cz h.q.hs s0 s1 h.q.he.1 h.bi h.pay.pole.1 h.pay.pos h.q.hv.2 s2 lev cm y h.q.hK h.q.hi
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,_⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 8 t h.q.he.1 lm lev h.q.hv.2 hw h.b0 h.q.ha hg h.so h.q.hv.1
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 6 h.q.hv.2 hw t hg h.so h.q.hv.1 h.q.ha h.b0 high.eq lev
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 21 ζ h.pay.pos h.cz um lev h.pay.pole.1 t h.q.hc h.q.hv.1 ie h.b0 h.so l hw y hg h.q.ha high.eq
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 22 ζ h.q.hL y high.eq um h.so lev h.q.hi h.pay.pole.1 hg h.q.ha h.q.hc h.cz t h.q.hv.2 h.q.he.1 h.bi h.pay.pos
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 23 ζ h.so h.pay.pole.1 h.q.hc h.q.he.1 h.pay.pos cm av lev h.bi y h.q.hi h.cz un hw l lm h.q.hv.2
   ·rcases splitGap53 h.q.hp (by decide) (11) with sg0|sg0
    ·rcases step53 e (0) with sb1|sb1
     ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 9 sb1 ie h.q.hv.1 high.eq h.so hg h.q.ha h.b0 sg0 t lev
     ·rcases splitGap53 h.q.hp (by decide) (10) with sg2|sg2
      ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 10 h.q.ha sg2 h.b0 h.q.hv.1 hg high.eq t h.q.hv.2 h.q.he.2 h.so lev
      ·rcases h.mains60 high with ⟨s3,s31⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33,s34⟩|⟨s3,s31,s32,s33,s34⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 24 ζ h.q.hi lev av h.q.hv.1 s3 t hg y sb1 h.q.hL h.q.hc h.pay.pos h.cz la h.so high.eq sg2
       ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 25 ζ h.so y la lev high.eq s4 ut g sb1 h.bi h.q.hc h.pay.pos s3 h.q.hL h.cz sg2 h.q.hi
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 11 hg s41 h.so high.eq h.q.hv.2 t lev h.b0 h.q.he.2 s4 sg0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 26 ζ s3 high.eq h.pay.pos cm y sb1 h.q.hL s32 h.so h.cz h.q.hi ut t lev hg sg2 h.bi
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 27 ζ high.w5 h.q.hv.1 lm h.pay.pos y lev h.bi h.cz sg2 h.q.hv.2 s3 h.so s31 h.q.hL sb1 h.q.hc ut
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 28 ζ y h.cz h.so h.q.hv.1 s3 lev lm ut sg2 h.bi h.q.hL h.pay.pos high.w5 h.q.hv.2 h.q.hc s31 sb1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa1|sa1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 9 ζ ay h.q.hL um ie h.q.hi h.cz g h.bi t h.q.hc h.pay.pos h.q.he.1 lev sa1 high.eq ut y sg0
     ·rcases h.mains60 high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
      ·rcases h.uCases with s3|⟨s3,s31,s32,s33,s34⟩
       ·rcases splitGap53 h.modT (by decide) (0) with st4|st4
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 s2 s3 st4
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 9 ζ t h.q.hL h.so h.q.he.1 st4 s3 y ie g h.bi h.q.hc sg0 lev h.pay.pos h.cz h.q.hi
       ·rcases splitGap53 h.q.hp (by decide) (12) with sg4|sg4
        ·rcases step53 e (0) with sb5|sb5
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 12 h.q.hv.1 sg4 t h.so ie hg h.b0 s32 sb5 lev high.eq
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 10 ζ t h.bi um sg0 h.q.hv.2 h.q.hi h.so h.q.hc sb5 lev y h.pay.pos s2 h.cz g h.q.hL
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 11 ζ sg4 h.pay.pos h.q.he.1 h.bi s2 h.cz h.q.hv.2 h.so t um h.q.hi h.q.hc g h.q.hL y lev
      ·rcases step53 a (2) with sp3|sp3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 29 ζ t h.bi s2 y h.pay.pos h.q.hc h.q.hi ie h.q.hL lev g h.q.he.1 sp3 high.eq h.cz sg0 ut
       ·rcases splitGap53 h.q.hp (by decide) (12) with sg4|sg4
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 30 ζ high.eq y sp3 ut h.so h.q.hv.1 sg4 h.q.hc t h.q.hL lev h.pay.pos hg h.b0 s2 h.cz ie
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 12 ζ sg4 lev h.q.hv.2 s2 h.pay.pos h.cz h.so g y h.q.hL h.q.he.1 h.q.hc h.q.hi h.bi ut t
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 10 ζ s21 lm lev sg0 h.bi h.so h.pay.pos h.q.hi s22 ut s2 sa1 h.q.hL y cm h.cz ie ya
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 31 ζ h.q.hi ie y sg0 h.cz lev high.eq g cm h.pay.pos h.bi ut h.q.hL s2 s21 h.so h.q.he.1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 0 ζ high.eq ut g ie h.q.hL s21 s2 h.so sg0 h.q.hi cm lev y h.cz h.q.he.1 h.pay.pos h.bi
   ·rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases splitGap53 h.q.hp (by decide) (10) with sg1|sg1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 1 ζ lm av s01 sg1 h.q.hv.1 lev h.pay.pos h.bi high.w2 t h.q.hc h.q.he.2 h.q.ha y l h.cz h.q.hv.2
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa2|sa2
      ·rcases h.uCases with s3|⟨s3,s31,s32,s33,s34⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 11 ζ y s01 h.q.hi lev ie s3 t h.cz h.pay.floor sg1 h.q.hc l ay sa2 h.bi high.eq h.q.he.1 g
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 sa2 s32 ay
      ·rcases splitGap53 h.q.hp (by decide) (11) with sg3|sg3
       ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
        ·rcases h.uCases with s5|⟨s5,s51,s52,s53,s54⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 12 ζ s01 sg3 s5 h.bi lm l sa2 ie g s4 h.cz h.q.hc t high.eq ya lev y h.pay.pos
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 2 ζ ie s01 h.q.hc h.cz h.bi s52 g s4 um t high.eq lm lev sg3 h.pay.pos y l
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s0 s44
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 3 ζ h.q.hi g ie lev l y sg3 high.eq high.w5 h.q.hc t uv s01 h.q.he.1 h.bi h.cz h.pay.floor
    ·rcases splitGap53 h.q.hp (by decide) (10) with sg1|sg1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 4 ζ h.q.he.2 y lev ut t s03 h.q.hc s0 h.q.hv.1 h.cz lm h.q.ha l ie sg1 h.bi high.w2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 5 ζ sg1 h.bi l s01 s03 high.eq h.q.he.1 y lev ut s0 t h.q.hc h.q.hi ie h.cz g
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 6 ζ h.q.hc h.q.ha h.bi g y l high.eq h.cz s03 s01 lm lev ut s0 h.q.hi s1 t
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 6 s1 high.w2 s02 h.q.hi s11 h.q.he.2
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 7 ζ l h.q.hv.2 h.q.hc t y high.eq lm ut h.q.hv.1 h.bi g s0 h.cz h.q.he.1 s03 lev s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 8 ζ h.bi h.cz s03 g ut h.q.he.1 lm h.q.hv.1 t s01 h.q.hc h.q.hv.2 s0 y l lev high.eq
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 9 ζ h.cz h.q.hi g lev ut h.bi h.q.hL h.q.hv.1 h.pay.pos h.q.ha h.q.he.1 t h.pay.floor cm high.w2 y um
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0x|⟨s0x,s0x2⟩|s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 10 ζ h.q.hi h.q.he.1 um h.cz g y h.q.hL h.q.hK h.so h.pay.pole.1 lev h.q.ha h.q.hv.2 lm h.bi cg h.pay.pos
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 11 ζ h.pay.pole.1 lev h.q.hv.2 y g lm high.eq s0x2 h.so h.bi h.q.hi um cg h.q.ha h.pay.pos h.cz h.q.he.1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 12 ζ h.cz h.pay.pos s0x h.q.hi h.bi h.q.hv.1 cm h.q.ha h.q.he.1 h.so av high.w2 h.q.hL y lm lev ut
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0x|⟨s0x,s0x2,s0x3⟩|s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 13 ζ h.pay.pole.1 un hw h.q.hi lm lev h.q.he.1 av y h.q.hv.2 h.bi h.cz hg cg h.pay.pos h.q.hL h.so
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 14 ζ lm um h.pay.pole.1 lev hg h.cz h.q.hi h.so h.bi h.q.he.1 cg y h.pay.pos h.q.ha h.q.hv.2 hw s0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 15 ζ lev lm h.pay.pole.1 h.cz hg hw h.bi un cg h.q.hL h.q.he.1 h.so h.q.hv.2 av y h.q.hi h.pay.pos
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 16 ζ av cm cg h.bi h.pay.pos h.q.ha lev ut h.q.hv.2 lm y h.cz h.q.hK h.so h.q.hL h.q.he.1 h.q.hi

theorem rA64y61 {P:ℤ} (hp:64≤P):Rules53 .a P ⟨1684235600,1925738800,-1808694200,559830500,934628800,-805080000,0,0,558256100,0,27939306,182850500,-878285317,270492500,44542068,10535200,44568096⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 8 ζ h.q.hi un h.q.hr h.pay.pole.1 l h.q.hK x y h.pay.pos h.q.he.1 h.cz h.q.hc h.b0 ezr
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 9 ζ ezr h.q.he.1 h.q.hr h.pay.pos x l y qz h.q.hc h.b0 un lev h.q.hi h.pay.pole.1 h.q.hK
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 17 ζ h.q.hr y s01 h.q.ha h.pay.floor erz h.q.hv.2 h.q.hX h.cz lev h.q.he.1 h.b0 um t h.q.hc h.q.hL h.q.hv.1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 18 ζ ar rb h.q.hi h.q.hX um h.q.hc s0 h.q.hv.2 re h.b0 h.cz lev s01 t y h.q.hL h.q.he.2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 13 ζ h.q.hv.2 s03 h.q.hX t h.b0 lev h.cz h.q.hc h.q.he.1 ay h.q.hr s0 ut h.q.hv.1 h.q.hL y h.oddLimit erz
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 14 ζ h.q.he.1 h.q.hX y h.oddLimit erz h.q.hL s03 ay lev t h.q.hv.2 h.cz h.q.hc ezr h.q.hr h.b0 h.q.hi h.pay.pole.1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 19 ζ h.q.hv.2 az t h.q.hL h.cz h.b0 s03 h.q.he.1 lev erz h.q.hX h.q.hc y ut s0 h.q.ha h.q.hv.1
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 15 ζ h.oddLimit h.cz h.b0 s1 s0 h.q.hv.2 t h.q.hv.1 h.q.hX s03 h.q.hL lev h.q.he.2 ut y h.q.hr ay h.q.hc
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s1 s0
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 16 ζ lev ar ay h.b0 h.q.hc s03 s0 ut ez t re h.q.hL y h.q.hX h.oddLimit s2 h.cz s1
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 20 ζ h.pay.pos s25 y h.b0 s26 h.pay.pole.1 h.q.hL s2 h.q.hX t s27 s03 h.q.hc h.cz h.pay.floor s21 h.q.hi
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 17 ζ h.oddLimit erz t h.q.hc y h.q.he.2 h.b0 ar h.cz ay ezr h.pay.pole.1 s03 h.q.hX un h.q.hv.2 lev h.q.hL
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 21 ζ um lev h.q.hc erz y t h.pay.floor rb h.q.hv.2 h.q.he.1 h.q.hr qz h.q.hX h.q.hL h.q.hv.1 h.q.ha h.b0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 22 ζ y um h.q.hL h.q.hv.1 h.b0 h.q.he.1 h.pay.floor h.q.hv.2 t h.q.hc h.q.ha erz h.q.hr h.cz h.q.hX rb lev
  ·have hkw:1≤k+w+i+(1-e):=by obtain ⟨m,hm⟩:=h.hd;have:=h.q.hp;have:=h.q.hi;have:=h.q.he;have:=h.q.hv.1;omega
   rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 13 ζ uk hkw s0 h.q.hL y s1 h.q.hc kwz lev t h.pay.pos h.q.hi x um h.cz h.b0
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s0 s14
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 14 ζ h.q.hc lev kwz h.q.hK h.q.hL h.b0 t h.q.hi s1 h.cz hkw s0 y ut x h.pay.pos
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     rcases h.neg hz with s2|⟨s2,s21⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 7 h.b0 s1 h.so h.q.hv.2 s2 s11 s01
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 15 ζ h.cz t x h.q.hL h.q.hi lev h.pay.pos kz y s21 h.b0 h.pay.pole.1 s16 s1 h.q.hc s15
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 23 ζ h.q.hc h.b0 lev h.q.he.1 h.pay.pole.1 t s01 h.q.hi h.q.hL h.pay.pos ez x az un h.cz y av
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 24 ζ av lev h.q.he.1 x un h.b0 h.cz az t h.q.hL ez s01 h.pay.pos h.q.hc h.pay.pole.1 y h.q.hi
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 25 ζ t s01 x ez h.pay.pos un av h.cz h.q.he.1 h.q.hi y h.b0 h.pay.pole.1 h.q.hL az h.q.hc lev
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 26 ζ ez h.q.hL s01 x un h.pay.pole.1 h.q.he.1 h.cz lev y az t h.b0 h.q.hc h.pay.pos h.q.hi av
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 27 ζ h.q.hX s03 h.q.hc h.cz h.q.hv.2 t h.so h.q.ha h.q.hL um h.b0 y h.q.hv.1 s01 lev h.pay.pole.1 h.q.he.2
  ·have hkw:1≤k+w+i+(1-e):=by obtain ⟨m,hm⟩:=h.hd;have:=h.q.hp;have:=h.q.hi;have:=h.q.he;have:=h.q.hv.1;omega
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 16 ζ h.b0 y qz t h.q.he.2 h.q.hv.2 h.so um h.pay.pos h.pay.pole.1 h.q.hc lev h.q.hX h.q.hL h.q.hi kwz
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 17 ζ t h.q.hv.2 h.q.hi h.q.hc lev h.pay.pole.1 h.q.hL h.q.he.2 y h.so h.q.hX h.cz um kwz h.b0 h.pay.pos
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 28 ζ lev h.pay.pos h.q.hv.2 h.pay.pole.1 h.q.hX h.q.he.2 s0 h.cz h.q.hL um h.b0 y h.q.hc h.q.hi hg h.q.hK
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 18 ζ h.pay.pole.1 s0 h.q.hv.2 h.q.hc h.b0 hg h.q.hi h.q.he.2 um y lev h.q.ha h.pay.pos h.so h.q.hL h.q.hX t h.cz
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 29 ζ s0 h.q.hL h.q.hi hg h.b0 h.so h.pay.pole.1 um h.q.he.2 h.pay.pos lev h.q.hv.2 t h.cz h.q.hc h.q.hX y
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 19 ζ um h.q.hL s0 h.cz h.q.hc h.pay.pole.1 h.q.hv.2 h.q.ha h.b0 h.q.hX lev h.so y h.q.he.2 j hg h.pay.pos h.q.hi
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 30 ζ h.q.hc h.q.hX h.pay.pos h.q.hi h.cz gr h.b0 um hg t h.pay.pole.1 y h.so l h.q.he.2 h.q.hv.2 lev
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 20 ζ h.q.hL h.q.hc h.q.ha gr h.cz y um h.pay.pole.1 hw h.q.he.2 h.pay.floor h.q.hX h.b0 h.q.hs lev t h.q.hi h.q.hv.2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 0 ζ h.so h.q.hv.2 lev h.cz h.b0 h.q.hi h.q.hc t h.pay.pole.1 h.pay.pos lmu xmu hs um hg y h.q.he.2 s0 h.q.ha
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 31 ζ hg y h.pay.pole.1 h.q.hi lmu h.q.hK h.pay.pos lev s0 h.cz um t xmu h.q.he.2 h.b0 h.q.hc h.q.hv.2
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 1 ζ h.b0 hs h.q.hi um h.so h.q.hv.2 hg xmu h.q.ha h.q.hc h.cz t lmu h.pay.pos lev y h.q.he.2 s0 h.pay.pole.1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 0 ζ h.q.hc h.q.hi lev s0 h.q.hK h.pay.pos y h.cz lmu t h.b0 h.q.he.2 hg um xmu h.pay.pole.1 h.q.hv.2
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 2 ζ hg h.q.hc h.q.ha hs h.pay.pole.1 lmu lev h.q.hv.2 h.cz h.q.he.2 h.so s0 y t xmu h.b0 um h.pay.pos h.q.hi
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 21 ζ h.q.hi y h.b0 um t s0 h.cz h.pay.pos xmu h.pay.pole.1 h.q.hv.2 lmu hk hg h.q.hc lev h.so h.q.he.2
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 3 ζ x lmu s0 h.q.hv.2 cm h.pay.pos h.b0 re h.q.he.2 h.q.hs um lev h.cz h.q.hi h.q.hc h.q.ha y h.pay.pole.1 h.q.hK
    ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 1 ζ g cm h.pay.pole.1 h.q.hK h.pay.pos h.b0 lmu um lev xmu h.q.hi s1 h.q.hv.2 y h.q.he.2 h.cz s0
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 18 ζ lev h.q.hi s1 y g h.pay.pos ut ur h.q.hr h.b0 s2 uk h.cz x cm re
      ·have s27:=hv s2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 2 ζ s25 s27 lev h.so h.pay.pole.1 x s2 y l h.pay.pos h.q.hi g h.cz h.b0 h.q.he.2 h.q.hc hk
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 4 ζ hs re y h.q.hv.2 h.q.ha h.cz s0 h.q.he.2 xmu lmu cm g h.pay.pos ut av h.b0 h.q.hi h.so lev
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 22 ζ h.cz lmu xmu lev g h.q.hv.2 hk um h.so h.b0 h.pay.pole.1 h.pay.pos h.q.hi s1 s0 h.q.he.2 y cm
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
      exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 5 s2c g lev cm
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 3 ζ h.q.hi h.q.he.2 s1 xmu h.q.hv.2 g um h.pay.pos s0 re h.cz h.q.hK h.b0 s21 lev y h.pay.pole.1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 23 ζ lev s2 s21 h.q.hi ut xmu h.so hk ue y h.q.hv.2 h.cz rv h.q.he.2 s0 h.b0 s1 h.pay.pos
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 4 ζ h.q.hi h.pay.pole.1 s2 cm h.q.he.2 h.b0 xmu h.q.hv.2 re s1 s0 h.pay.pos h.q.hK h.cz y lev um
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,_⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 13 h.q.hv.2 h.q.ha hw lev h.so t h.q.he.1 h.q.hv.1 lm hg h.b0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 7 lev hw h.q.ha high.eq t h.so hg h.b0 h.q.hv.2 h.q.hv.1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 24 ζ um t h.q.he.2 h.q.hv.1 h.pay.pos h.q.ha l hg hw h.b0 h.pay.pole.1 h.q.hc h.q.hX y h.so high.eq lev h.cz
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 25 ζ h.q.hi h.q.hv.2 h.pay.pole.1 h.q.hL lm h.pay.pos h.q.ha y h.q.he.2 h.q.hc h.b0 um h.q.hX h.so high.eq h.cz lev hg
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 26 ζ h.q.hv.2 h.pay.pole.1 h.pay.pos lm cm h.q.hi h.b0 hw av lev h.q.hX h.so l un h.q.hc y h.cz h.q.he.2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 27 ζ high.eq h.q.hL hg h.b0 h.q.hi x t h.q.hc h.cz h.q.he.2 y h.q.hv.1 av h.q.ha ut la lev h.pay.pos
   ·rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i (0) with sb2|sb2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 28 ζ h.q.ha lm l h.pay.floor t av h.b0 s1 lev y sb2 h.q.he.2 high.eq h.cz g h.q.hX h.q.hc s01
      ·rcases splitGap53 h.q.hp (by decide) (20) with sg3|sg3
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 8 h.q.hv.1 lm h.q.hv.2 h.q.he.2 sg3 h.q.ha lev hg
       ·rcases splitGap53 h.q.hp (by decide) (21) with sg4|sg4
        ·rcases h.uCases with s5|⟨s5,s51,s52,s53,s54⟩
         ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh6|sh6
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 29 ζ y h.pay.floor ie s01 sh6 lm g l h.b0 t high.eq s5 sb2 h.q.hc h.cz h.q.hX s1 sg3
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 9 h.q.he.2 h.q.hv.1 lm ie h.q.ha hg sg4 sh6
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 10 s52 ie hg lm lev h.q.he.2 h.q.hv.1 sg4
        ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh5|sh5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 30 ζ sh5 h.q.hX high.eq l g sb2 s1 h.cz h.b0 high.w5 t um h.q.hc ie sg4 s01 h.pay.floor y
         ·rcases splitGap53 h.modT (by decide) (6) with st6|st6
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 31 ζ high.eq s01 av y h.q.he.2 h.cz h.q.hX h.b0 g s1 t h.pay.floor h.q.hc sh5 ie st6 lm l
          ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (5) with sh7|sh7
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 0 ζ s1 h.b0 sh7 h.q.ha h.cz g lm l ie high.eq t st6 h.q.he.2 av h.q.hc h.q.hX y h.pay.floor
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 1 ζ h.pay.floor h.q.hc h.q.he.2 h.b0 h.cz av sh7 h.q.hX ie l s01 h.q.ha y t lm high.eq g s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 s14 s0
    ·rcases step53 e (0) with sb1|sb1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 2 ζ lev s03 h.q.hv.1 y ut s0 high.eq h.q.hX high.w2 h.b0 t h.q.hi h.cz l h.q.hc g high.w5 sb1
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases step53 i (0) with sb3|sb3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 3 ζ g high.eq s03 ut h.b0 lev sb3 s2 h.cz t s02 l h.q.hX y s0 sb1 h.q.hc h.q.ha
       ·rcases splitGap53 h.q.hp (by decide) (20) with sg4|sg4
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 11 h.q.ha lev h.q.hv.2 lm h.q.hv.1 h.q.he.2 sg4 hg
        ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh5|sh5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 4 ζ sh5 y h.q.hX s2 ut sg4 sb3 sb1 h.cz h.b0 l t h.q.hc high.eq lm s03 s0 g
         ·rcases step53 p (213) with sp6|sp6
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 5 ζ h.cz lm h.q.hv.1 sh5 h.q.hc h.q.hX l s0 y s03 h.b0 sp6 g t h.q.hv.2 ut high.eq h.q.he.2
          ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (5) with sh7|sh7
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 6 ζ h.cz h.q.ha sh7 h.b0 h.q.hc sb3 lm h.q.he.2 sp6 ut t h.q.hX s0 l s2 y high.eq g
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 7 ζ g s0 h.q.hX sh7 h.q.he.2 h.q.ha s2 t y lm h.q.hv.2 h.cz ut high.eq l h.q.hc h.b0 s03
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 8 ζ s21 high.eq l lev h.pay.pole.1 s25 s03 h.q.hX s2 y t h.q.hc h.b0 h.cz h.q.he.2 high.w2 g h.q.hi
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 e (0) with sb2|sb2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 6 h.q.hi s01 s1 sb2
      ·rcases splitGap53 h.q.hp (by decide) (20) with sg3|sg3
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 12 hg h.q.hv.1 sg3 lm h.q.hv.2 h.q.he.2 lev h.q.ha
       ·rcases step53 a (0) with sp4|sp4
        ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh5|sh5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 9 ζ sh5 high.eq h.q.hc s03 sg3 l sp4 g t h.q.hX s1 s0 h.q.hi y h.cz h.b0 sb2 ut
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 10 ζ l h.q.hX ut y g s03 h.q.he.2 sh5 h.cz h.b0 s1 s0 h.q.ha s01 lm t h.q.hc high.eq
        ·rcases splitGap53 h.q.hp (by decide) (21) with sg5|sg5
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 13 h.q.he.2 hg s1 sp4 sg5 lev lm s01
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 11 ζ h.b0 t h.q.he.2 ut l sg5 lm s03 sp4 s0 s1 h.q.hX high.eq y h.cz g s01 cm
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 8 h.q.hi s11 high.w2 s02 h.q.he.2 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 12 ζ h.q.hc h.b0 h.q.hv.1 h.q.hv.2 l h.q.hX lev t um lm high.eq h.pay.pole.1 h.q.he.1 h.cz y s03 s01 g
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 13 ζ h.cz um h.q.hv.1 h.q.hX s01 lm lev t h.q.hc y l h.q.hv.2 s03 h.q.he.1 h.pay.pole.1 h.b0 g high.eq
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 14 ζ um h.cz h.q.hv.1 h.q.ha h.q.hL cm lev ut y h.q.he.2 h.pay.floor h.b0 g h.q.hX high.w2 t h.pay.pos h.q.hi
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0x|⟨s0x,s0x2⟩|s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 15 ζ lm h.q.hX h.q.hi h.q.hv.2 um g high.eq h.q.hL h.so h.cz h.q.ha h.q.he.2 lev h.pay.pos h.b0 h.pay.pole.1 y cg
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 5 ζ h.q.hK h.q.hv.2 lev h.b0 h.q.he.2 g h.q.hX h.q.ha lm um h.cz y cg h.pay.pos h.q.hi s0x2 h.pay.pole.1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 16 ζ h.b0 h.q.hL h.q.ha h.q.hi y lm h.q.he.2 av high.w2 h.pay.pos ut h.cz cm h.so h.q.hv.1 h.q.hX lev s0x
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0x|⟨s0x,s0x2,s0x3⟩|s0x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 17 ζ h.q.he.2 h.q.hv.2 um h.pay.pos h.q.hL h.so lm h.q.hX cg hg y hw h.q.ha lev h.cz h.q.hi h.b0 h.pay.pole.1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 18 ζ h.q.hi lm hw h.q.hX hg h.q.he.2 h.b0 h.pay.pos h.q.hv.2 h.pay.pole.1 cg um s0x2 h.cz lev h.so h.q.ha y
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 19 ζ h.cz hg h.pay.pos hw h.q.ha um h.q.hi h.so lev h.q.he.2 h.q.hL cg h.q.hX h.pay.pole.1 y h.b0 h.q.hv.2 lm
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 20 ζ h.q.hL cg h.so h.q.hi un h.pay.pole.1 h.q.he.2 y h.b0 av h.cz hw h.q.hv.2 cm h.q.hX lm h.pay.pos lev
