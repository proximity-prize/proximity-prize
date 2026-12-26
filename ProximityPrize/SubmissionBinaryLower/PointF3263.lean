import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18540540 (.sub (.v 0) (.v 1))) (.mul 17517523 (.v 1))) (.mul (-16452444) (.v 2))) (.mul 4584629 (.v 3))) (.mul 9010005 (.sub (.v 4) (.v 5)))) (.mul (-13594034) (.v 6))) (.mul (-1700649) (.sub (.v 7) (.v 5)))) (.mul 2473057 (.v 8))) (.mul 247329 (.v 9))) (.mul 2894909 (.v 10))) (.mul 384569 (.v 11))) (.mul 94624 (.v 12))) (.mul 140018 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.neg (.k 32)) (.v 11)
private noncomputable def fr16:FQ.R:=.le (.mul (-2) (.k 32)) (.v 12)
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr18:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr19:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr20:FQ.R:=.le (.k 32) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr21:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr22:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr23:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr24:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr25:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr26:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr27:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr28:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr29:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr30:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr32:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr33:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr34:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr35:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr36:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr37:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr39:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr40:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr41:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr42:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr43:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr44:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr45:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr46:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr47:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr48:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr49:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fr50:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr51:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr52:FQ.R:=.le (.v 9) (.k 62)
private noncomputable def fr53:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr54:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr55:FQ.R:=.le (.k 32) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr56:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 40 (.v 3))) (.mul 10 (.v 7))) (.k 2)) (.mul 3 (.add (.add (.v 6) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr57:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr58:FQ.R:=.le (.v 6) (.k 62)
private noncomputable def fr59:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr60:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr61:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr62:FQ.R:=.le (.v 14) (.k 2)
private noncomputable def fr63:FQ.R:=.le (.add (.k 62) (.k 1)) (.v 9)
private noncomputable def fr64:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 14)
private noncomputable def fr65:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr66:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr67:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr68:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 7)
private noncomputable def fr69:FQ.R:=.le (.v 6) (.k 88)
private noncomputable def fr70:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr71:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr72:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr73:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 9)
private noncomputable def fr74:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def fr75:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 3)
private noncomputable def fr76:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def fr77:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def fr78:FQ.R:=.le (.v 9) (.k 88)
private noncomputable def fr79:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr80:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 4)
private noncomputable def fr81:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr82:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 32))
private noncomputable def fr83:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 3))
private noncomputable def fr84:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr86:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr87:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.neg (.k 2)))
private noncomputable def fr88:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr89:FQ.R:=.le (.mul 32 (.add (.neg (.k 2)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr90:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr91:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr92:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr93:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr94:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18540540 (.sub (.v 0) (.v 1))) (.mul 17517523 (.v 1))) (.mul (-16452444) (.v 2))) (.mul 4584629 (.v 3))) (.mul 9010005 (.sub (.v 4) (.v 5)))) (.mul (-13594034) (.v 6))) (.mul (-1700649) (.sub (.v 7) (.v 5)))) (.mul 2473057 (.v 8))) (.mul 50 (.v 6))) (.mul 247329 (.v 9))) (.mul 2894909 (.v 10))) (.mul (-6022633) (.v 15))) (.mul 384569 (.v 11))) (.mul 94624 (.v 12))) (.mul 140018 (.v 13))) (.k 0)
private noncomputable def fr95:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 8)
private noncomputable def fr96:FQ.R:=.le (.k 32) (.v 15)
private noncomputable def fr97:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 13)
private noncomputable def fr98:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr99:FQ.R:=.le (.add (.v 14) (.mul 2 (.v 15))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr100:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18540540 (.sub (.v 0) (.v 1))) (.mul 17517523 (.v 1))) (.mul (-16452444) (.v 2))) (.mul 4584629 (.v 3))) (.mul 9010005 (.sub (.v 4) (.v 5)))) (.mul (-13594034) (.v 6))) (.mul (-1700649) (.sub (.v 7) (.v 5)))) (.mul 2473057 (.v 8))) (.mul 50 (.v 6))) (.mul 247329 (.v 9))) (.mul 2894909 (.v 10))) (.mul (-6022633) (.v 14))) (.mul 384569 (.v 11))) (.mul 94624 (.v 12))) (.mul 140018 (.v 13))) (.k 0)
private noncomputable def fr101:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr102:FQ.R:=.le (.sub (.v 14) (.k 32)) (.v 8)
private noncomputable def fr103:FQ.R:=.le (.k 32) (.v 14)
private noncomputable def fr104:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fr105:FQ.R:=.le (.sub (.add (.mul 2 (.v 14)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr106:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr107:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def fr108:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr109:FQ.R:=.le (.mul (-15) (.k 32)) (.v 13)
private noncomputable def fr110:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr111:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def fr112:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def fr113:FQ.R:=.le (.mul (-10) (.k 32)) (.v 13)
private noncomputable def fr114:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr115:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def fr116:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr117:FQ.R:=.le (.v 16) (.mul 2 (.k 32))
private noncomputable def fr118:FQ.R:=.le (.mul 2 (.k 32)) (.v 11)
private noncomputable def fr119:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def fr120:FQ.R:=.le (.v 15) (.mul 2 (.k 32))
private noncomputable def fr121:FQ.R:=.le (.v 16) (.mul 3 (.k 32))
private noncomputable def fr122:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def fr123:FQ.R:=.le (.mul 6 (.k 32)) (.v 13)
private noncomputable def fr124:FQ.R:=.le (.v 15) (.mul 3 (.k 32))
private noncomputable def fr125:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 7))
private noncomputable def fr126:FQ.R:=.eq (.v 14) (.k 32)
private noncomputable def fr127:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr128:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr129:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def fr130:FQ.R:=.le (.mul 3 (.k 32)) (.v 12)
private noncomputable def fr131:FQ.R:=.le (.mul 30 (.k 32)) (.v 13)
private noncomputable def fr132:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr133:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr134:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr135:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr136:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr137:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr138:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr139:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr140:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr141:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 11)
private noncomputable def fr142:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 32))) (.v 12)
private noncomputable def fr143:FQ.R:=.le (.mul 2 (.k 32)) (.v 15)
private noncomputable def fr144:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 5 (.v 16))) (.v 13)
private noncomputable def fr145:FQ.R:=.le (.mul 2 (.k 32)) (.v 0)
private noncomputable def fr146:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def fr147:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr148:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 11)
private noncomputable def fr149:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 32))) (.v 12)
private noncomputable def fr150:FQ.R:=.le (.mul 2 (.k 32)) (.v 14)
private noncomputable def fr151:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 5 (.v 15))) (.v 13)
private noncomputable def fr152:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr153:FQ.R:=.eq (.v 14) (.mul 3 (.k 32))
private noncomputable def fr154:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr155:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 14)) (.k 32))
private noncomputable def fr156:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr157:FQ.R:=.le (.mul 4 (.v 14)) (.v 15)
private noncomputable def fr158:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def fr159:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr160:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def fr161:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr162:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr163:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 32))
private noncomputable def fr164:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 32))
private noncomputable def fr165:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fr166:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr167:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def fr168:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def fr169:FQ.R:=.le (.mul 0 (.k 32)) (.v 13)
private noncomputable def fr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def fr171:FQ.R:=.le (.mul (-13) (.k 32)) (.v 13)
private noncomputable def fr172:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def fr173:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def fr174:FQ.R:=.le (.mul (-3) (.k 32)) (.v 13)
private noncomputable def fr175:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def fr176:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fr177:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def fr178:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr179:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def fr180:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def fr181:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 32))
private noncomputable def fr182:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr183:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr184:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 11))
private noncomputable def fr185:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr186:FQ.R:=.eq (.v 15) (.k 32)
private noncomputable def fr187:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr188:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr189:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr190:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr191:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def fr192:FQ.R:=.le (.mul (-12) (.k 32)) (.v 13)
private noncomputable def fr193:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def fr194:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def fr195:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)))) (.mul 2 (.v 9))
private noncomputable def fr196:FQ.R:=.le (.v 9) (.k 53)
private noncomputable def fr197:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def fr198:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr199:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr200:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr201:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr202:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr203:FQ.R:=.le (.v 2) (.k 21)
private noncomputable def fr204:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 0)
private noncomputable def fr205:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 10))
private noncomputable def fr206:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr207:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr208:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr209:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fr210:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr211:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr212:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr213:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr214:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr215:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr216:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr217:FQ.R:=.le (.mul (-9) (.k 32)) (.v 13)
private noncomputable def fr218:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr219:FQ.R:=.eq (.v 15) (.mul 2 (.k 32))
private noncomputable def fr220:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr221:FQ.R:=.le (.mul (-6) (.k 32)) (.v 13)
private noncomputable def fr222:FQ.R:=.eq (.v 15) (.mul 3 (.k 32))
private noncomputable def fr223:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr224:FQ.R:=.le (.mul 4 (.k 32)) (.v 15)
private noncomputable def fr225:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17662273 (.sub (.v 0) (.v 1))) (.mul 17810434 (.v 1))) (.mul (-16729549) (.v 2))) (.mul 4841073 (.v 3))) (.mul 8981588 (.sub (.v 4) (.v 5)))) (.mul (-13822061) (.v 6))) (.mul (-1702505) (.sub (.v 7) (.v 5)))) (.mul 2884682 (.v 8))) (.mul 251475 (.v 9))) (.mul 2104480 (.v 10))) (.mul 467304 (.v 11))) (.mul 160257 (.v 12))) (.k 0)
private noncomputable def fr226:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 13)
private noncomputable def fr227:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr228:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr229:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr230:FQ.R:=.le (.v 13) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr231:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul 2 (.v 7)))
private noncomputable def fr232:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr233:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.v 13) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr234:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 13))
private noncomputable def fr235:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr236:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 13)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr237:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 13)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr238:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 13)) (.v 6)) (.v 9)
private noncomputable def fr239:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 13))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr240:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 14)))
private noncomputable def fr241:FQ.R:=.le (.sub (.v 13) (.v 14)) (.mul 2 (.k 0))
private noncomputable def fr242:FQ.R:=.le (.sub (.v 13) (.v 14)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr243:FQ.R:=.le (.v 13) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr244:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 13) (.v 14))
private noncomputable def fr245:FQ.R:=.le (.v 13) (.k 2)
private noncomputable def fr246:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 13)
private noncomputable def fr247:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr248:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr249:FQ.R:=.le (.v 4) (.k 8)
private noncomputable def fr250:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 4)
private noncomputable def fr251:FQ.R:=.le (.add (.sub (.v 13) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr252:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def fr253:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr254:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr255:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr256:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17662273 (.sub (.v 0) (.v 1))) (.mul 17810434 (.v 1))) (.mul (-16729549) (.v 2))) (.mul 4841073 (.v 3))) (.mul 8981588 (.sub (.v 4) (.v 5)))) (.mul (-13822061) (.v 6))) (.mul (-1702505) (.sub (.v 7) (.v 5)))) (.mul 2884682 (.v 8))) (.mul 21100895 (.v 6))) (.mul 251475 (.v 9))) (.mul 2104480 (.v 10))) (.mul (-6676885) (.v 14))) (.mul 467304 (.v 11))) (.mul 160257 (.v 12))) (.k 0)
private noncomputable def fr257:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 12)
private noncomputable def fr258:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr259:FQ.R:=.le (.add (.v 13) (.mul 2 (.v 14))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr260:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17662273 (.sub (.v 0) (.v 1))) (.mul 17810434 (.v 1))) (.mul (-16729549) (.v 2))) (.mul 4841073 (.v 3))) (.mul 8981588 (.sub (.v 4) (.v 5)))) (.mul (-13822061) (.v 6))) (.mul (-1702505) (.sub (.v 7) (.v 5)))) (.mul 2884682 (.v 8))) (.mul 21100895 (.v 6))) (.mul 251475 (.v 9))) (.mul 2104480 (.v 10))) (.mul (-6676885) (.v 13))) (.mul 467304 (.v 11))) (.mul 160257 (.v 12))) (.k 0)
private noncomputable def fr261:FQ.R:=.le (.sub (.v 13) (.k 32)) (.v 8)
private noncomputable def fr262:FQ.R:=.le (.k 32) (.v 13)
private noncomputable def fr263:FQ.R:=.le (.sub (.add (.mul 2 (.v 13)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr264:FQ.R:=.le (.mul (-15) (.k 32)) (.v 12)
private noncomputable def fr265:FQ.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def fr266:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr267:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr268:FQ.R:=.le (.add (.mul 2 (.v 14)) (.v 13)) (.add (.v 7) (.v 4))
private noncomputable def fr269:FQ.R:=.le (.mul (-10) (.k 32)) (.v 12)
private noncomputable def fr270:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 13) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fr271:FQ.R:=.le (.v 14) (.k 32)
private noncomputable def fr272:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fr273:FQ.R:=.le (.v 14) (.mul 2 (.k 32))
private noncomputable def fr274:FQ.R:=.le (.mul 6 (.k 32)) (.v 12)
private noncomputable def fr275:FQ.R:=.le (.v 14) (.mul 3 (.k 32))
private noncomputable def fr276:FQ.R:=.le (.v 7) (.k 10)
private noncomputable def fr277:FQ.R:=.le (.k 32) (.v 4)
private noncomputable def fr278:FQ.R:=.le (.v 5) (.mul 3 (.k 32))
private noncomputable def fr279:FQ.R:=.le (.sub (.mul 4 (.v 4)) (.mul 2 (.add (.v 2) (.v 0)))) (.v 5)
private noncomputable def fr280:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 7))
private noncomputable def fr281:FQ.R:=.eq (.v 13) (.k 32)
private noncomputable def fr282:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 7)
private noncomputable def fr283:FQ.R:=.le (.mul 30 (.k 32)) (.v 12)
private noncomputable def fr284:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 5 (.v 15))) (.v 12)
private noncomputable def fr285:FQ.R:=.le (.sub (.v 14) (.k 32)) (.v 11)
private noncomputable def fr286:FQ.R:=.le (.mul 2 (.k 32)) (.v 13)
private noncomputable def fr287:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 5 (.v 14))) (.v 12)
private noncomputable def fr288:FQ.R:=.eq (.v 8) (.v 13)
private noncomputable def fr289:FQ.R:=.eq (.v 13) (.mul 3 (.k 32))
private noncomputable def fr290:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 8))
private noncomputable def fr291:FQ.R:=.le (.v 14) (.sub (.mul 4 (.v 13)) (.k 32))
private noncomputable def fr292:FQ.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def fr293:FQ.R:=.le (.mul 4 (.v 13)) (.v 14)
private noncomputable def fr294:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 13)) (.v 4))
private noncomputable def fr295:FQ.R:=.le (.mul 0 (.k 32)) (.v 12)
private noncomputable def fr296:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 3 (.k 32))
private noncomputable def fr297:FQ.R:=.le (.v 4) (.k 28)
private noncomputable def fr298:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 13)) (.v 0))
private noncomputable def fr299:FQ.R:=.le (.mul (-13) (.k 32)) (.v 12)
private noncomputable def fr300:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 14))
private noncomputable def fr301:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 4)
private noncomputable def fr302:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr303:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr304:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def fr305:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr306:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 32))
private noncomputable def fr307:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def fr308:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr309:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr310:FQ.R:=.le (.mul (-3) (.k 32)) (.v 12)
private noncomputable def fr311:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr312:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fr313:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def fr314:FQ.R:=.le (.mul (-12) (.k 32)) (.v 12)
private noncomputable def fr315:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr316:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13))
private noncomputable def fr317:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)))) (.mul 2 (.v 9))
private noncomputable def fr318:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 13))
private noncomputable def fr319:FQ.R:=.le (.v 9) (.k 79)
private noncomputable def fr320:FQ.R:=.le (.add (.k 79) (.k 1)) (.v 9)
private noncomputable def fr321:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr322:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr323:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.k 0)
private noncomputable def fr324:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr325:FQ.R:=.le (.mul (-9) (.k 32)) (.v 12)
private noncomputable def fr326:FQ.R:=.eq (.v 14) (.mul 2 (.k 32))
private noncomputable def fr327:FQ.R:=.le (.mul (-6) (.k 32)) (.v 12)
private noncomputable def fr328:FQ.R:=.le (.mul 4 (.k 32)) (.v 14)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr145,fr146],[1,1]⟩,⟨[fr133,fr137],[1,1]⟩,⟨[fr137,fr133],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr136,fr137,fr138],[1,1,1]⟩,⟨[fr136,fr204,fr205],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr66,fr67,fr81,fr82,fr83],[4,4,4,1,4]⟩,⟨[fr178,fr179,fr180,fr181,fr182,fr183,fr184],[10,12,(-6),1,(-6),2,10]⟩,⟨[fr200,fr32,fr179,fr201,fr198,fr202,fr203],[7,6,8,2,3,3,12]⟩,⟨[fr200,fr2,fr211,fr59,fr212,fr213],[2,1,1,(-3),1,1]⟩,⟨[fr214,fr211,fr59,fr212,fr215],[1,1,(-5),1,1]⟩,⟨[fr200,fr54,fr277,fr278,fr279,fr59,fr280],[2,2,4,1,1,(-2),2]⟩,⟨[fr200,fr2,fr211,fr213,fr59,fr212],[2,1,1,1,(-3),1]⟩]
private theorem frk2:FQ.allOk 6 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr32,fr54,fr55,fr56,fr57,fr58,fr59,fr60,fr61],[10,135,20,1,1,5,(-135),65,80]⟩,⟨[fr66,fr67,fr55,fr56,fr68,fr53,fr69,fr70],[93,93,10,1,15,98,3,60]⟩,⟨[fr17,fr24,fr31,fr66,fr159,fr160,fr161,fr162,fr163],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr17,fr24,fr31,fr66,fr159,fr160,fr161,fr162,fr164],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr17,fr24,fr31,fr66,fr159,fr160,fr162,fr296,fr297],[14,6,6,2,2,12,(-6),1,10]⟩]
private theorem frk3:FQ.allOk 8 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr90,fr17,fr24,fr254,fr66,fr303,fr304,fr305,fr306,fr307],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr17,fr254,fr66,fr303,fr304,fr308,fr305,fr306,fr175,fr309],[14,6,2,2,12,6,(-6),1,16,6]⟩]
private theorem frk4:FQ.allOk 9 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr225,fr1,fr2,fr66,fr25,fr4,fr5,fr6,fr7,fr8,fr9,fr11,fr12,fr13],[2,5769364,11321617,296922,600,502950,4208960,3643593,10915773,3642993,13085356,(-9680946),934608,320514]⟩,⟨[fr225,fr1,fr15,fr2,fr66,fr44,fr27,fr28,fr9,fr227,fr29,fr71,fr73,fr74],[2,5769364,934608,23953102,296322,14558166,7279083,3572070,14943514,320514,3070123,5429628,502950,1856358]⟩,⟨[fr225,fr1,fr15,fr42,fr2,fr66,fr25,fr4,fr27,fr84,fr28,fr85,fr247,fr87],[3,8654046,1401912,5171356,44340208,3917938,3473455,754425,6313440,9210369,36294827,25310704,480771,1447710]⟩,⟨[fr225,fr1,fr15,fr42,fr2,fr66,fr25,fr4,fr247,fr88,fr89,fr50,fr70,fr91],[12,34616184,5607648,52341424,133424340,27952244,26174312,3017700,1923084,113523308,22589987,96057340,87348996,25253760]⟩,⟨[fr225,fr1,fr15,fr2,fr248,fr66,fr4,fr5,fr247,fr88,fr89,fr50,fr70,fr249],[4,11538728,1869216,44474780,26174312,592644,1005900,8417920,641028,55288244,5348803,66918196,29116332,26171912]⟩,⟨[fr225,fr1,fr15,fr2,fr66,fr4,fr5,fr85,fr247,fr88,fr89,fr50,fr70,fr132],[4,11538728,1869216,70646692,592644,1005900,8417920,2400,641028,55288244,11891781,66918196,29116332,26174312]⟩,⟨[fr225,fr1,fr15,fr42,fr17,fr66,fr25,fr4,fr5,fr28,fr104,fr247,fr70,fr72],[2,5769364,934608,21500685,27974983,14118983,13822661,502950,4208960,6143437,965140,320514,14558166,28380827]⟩,⟨[fr225,fr1,fr15,fr2,fr66,fr4,fr5,fr104,fr247,fr92,fr253,fr70,fr93,fr254],[2,5769364,934608,35324546,296322,502950,4208960,965140,320514,33459098,13822661,14558166,27644122,28380827]⟩,⟨[fr225,fr1,fr15,fr2,fr66,fr4,fr5,fr10,fr104,fr247,fr92,fr70,fr93,fr255],[1,2884682,467304,11118695,148161,251475,2104480,6543578,482570,160257,(-3636690),7279083,13822061,7279083]⟩]
private theorem frk5:FQ.allOk 13 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,2473057,5863833,1023017,247329,2894909,1940944,5368412,1940944,6284678,600,(-4584029),384569,94624,140018]⟩,⟨[fr0,fr1,fr15,fr16,fr2,fr3,fr44,fr27,fr28,fr9,fr21,fr29,fr71,fr73,fr74],[1,2473057,384569,94624,13746076,1023017,7309356,3654678,2969850,6741297,140018,759769,3426469,247329,456019]⟩,⟨[fr0,fr1,fr15,fr16,fr42,fr2,fr66,fr25,fr4,fr27,fr84,fr28,fr85,fr86,fr87],[4,9892228,1538276,378496,13983640,53821800,2262252,6354320,989316,11579636,6078152,40392496,35591744,560072,2849213]⟩,⟨[fr0,fr1,fr15,fr16,fr42,fr2,fr66,fr25,fr4,fr5,fr86,fr88,fr89,fr50,fr70],[12,29676684,4614828,1135488,50275024,147063144,12864908,25141112,2967948,34738908,1680216,112853384,19665707,96864880,87712272]⟩,⟨[fr0,fr1,fr15,fr16,fr42,fr2,fr3,fr4,fr90,fr84,fr86,fr88,fr89,fr50,fr91],[4,9892228,1538276,378496,25138712,44928980,4092068,989316,4096312,25141112,560072,29237424,4460143,65809776,11579636]⟩,⟨[fr0,fr1,fr15,fr16,fr2,fr3,fr4,fr5,fr10,fr86,fr88,fr89,fr92,fr70,fr93],[4,9892228,1538276,378496,44928980,4092068,989316,11579636,25141112,560072,29237424,4460143,15527552,29237424,25138712]⟩,⟨[fr225,fr1,fr15,fr31,fr17,fr32,fr66,fr4,fr226,fr8,fr9,fr20,fr227,fr228,fr229],[1548,4465487736,723386592,5567603088,26978303360,3907282092,229353228,208298020,1052661820,3150091112,22761400584,1746118367,248077836,147735420,180985280]⟩,⟨[fr225,fr1,fr15,fr31,fr17,fr66,fr230,fr4,fr27,fr28,fr20,fr227,fr228,fr29,fr231],[4,11538728,1869216,526238114,500049996,592644,186314138,1005900,14558166,566968192,78406229,641028,14558166,6140246,200872304]⟩,⟨[fr225,fr1,fr15,fr31,fr17,fr32,fr66,fr230,fr27,fr9,fr20,fr227,fr228,fr29,fr232],[12,34616184,5607648,18405664,121340364,25814656,1777932,14498330,43674498,176135976,13484303,1923084,590170,18420738,1508850]⟩,⟨[fr225,fr1,fr15,fr66,fr230,fr5,fr44,fr27,fr28,fr8,fr9,fr20,fr227,fr228,fr233],[212,611552584,99068448,31410132,773827270,225817600,940188498,220332160,115222520,551250638,1164470296,269096473,33974484,25863230,26656350]⟩,⟨[fr225,fr1,fr15,fr17,fr32,fr66,fr44,fr27,fr9,fr20,fr227,fr228,fr29,fr234,fr235],[12,34616184,5607648,59806024,5613815,1777932,27450006,43674498,130280306,13484303,1923084,590170,18420738,22927835,1508850]⟩,⟨[fr225,fr1,fr15,fr66,fr230,fr5,fr44,fr27,fr28,fr8,fr9,fr20,fr227,fr228,fr236],[212,611552584,99068448,31410132,2081497270,328922350,253661748,117227410,1437981020,654355388,399986296,319391473,33974484,51010730,26656350]⟩,⟨[fr225,fr1,fr15,fr66,fr230,fr5,fr44,fr27,fr28,fr8,fr9,fr20,fr227,fr228,fr237],[212,611552584,99068448,31410132,1830022270,160434100,452326998,285715660,1070827520,485867138,752051296,289214473,33974484,35922230,26656350]⟩,⟨[fr225,fr1,fr15,fr31,fr17,fr32,fr14,fr66,fr4,fr238,fr8,fr9,fr20,fr227,fr229],[1548,4465487736,723386592,7146595818,29083627000,2328289362,1052661820,229353228,60562600,147735420,4729083842,22761400584,1746118367,248077836,180985280]⟩,⟨[fr225,fr1,fr15,fr31,fr17,fr24,fr32,fr66,fr226,fr8,fr9,fr20,fr227,fr239,fr229],[108,311545656,50468832,475781468,2389370280,297947160,116713632,16001388,135796500,126241332,1754967624,149649367,17307756,4844140,12626880]⟩,⟨[fr225,fr1,fr15,fr42,fr2,fr66,fr230,fr5,fr6,fr28,fr8,fr20,fr227,fr239,fr231],[4,11538728,1869216,5750880,27006912,592644,41262812,8417920,8998332,28803532,19057332,13997899,641028,335300,46292312]⟩,⟨[fr225,fr1,fr15,fr31,fr2,fr17,fr32,fr66,fr230,fr27,fr9,fr20,fr227,fr29,fr232],[4,11538728,1869216,3577818,8262380,35725428,8998332,592644,5029500,14558166,56351312,4101321,641028,6140246,502950]⟩,⟨[fr225,fr1,fr15,fr2,fr66,fr230,fr5,fr6,fr7,fr28,fr8,fr9,fr20,fr227,fr233],[4,11538728,1869216,10319759,592644,15088500,8417920,13572861,15543471,7541850,13572861,16115312,4101321,641028,502950]⟩,⟨[fr225,fr1,fr15,fr17,fr66,fr5,fr27,fr226,fr7,fr8,fr9,fr20,fr227,fr234,fr235],[4,11538728,1869216,22118432,592644,1244046,7173874,4800,8257580,3248302,41267612,4101321,641028,7541850,502950]⟩,⟨[fr225,fr1,fr15,fr17,fr66,fr27,fr28,fr9,fr20,fr227,fr239,fr29,fr236,fr52,fr53],[13076,37720101832,6110467104,97953780560,1937353236,47590644654,30783320708,142963021288,10947638129,2095520532,1177419392,20072464174,220766136,685503348,55443384828]⟩,⟨[fr225,fr1,fr15,fr66,fr230,fr27,fr9,fr20,fr227,fr239,fr29,fr236,fr63,fr246,fr65],[7000,20192774000,3271128000,1037127000,25095723830,25476790500,58553421500,3496976540,1121799000,362300952,10745430500,149828027,373766090,18543995950,35640360605]⟩,⟨[fr225,fr1,fr15,fr17,fr66,fr27,fr28,fr9,fr20,fr227,fr239,fr29,fr236,fr71,fr72],[36,103848552,16822944,646036896,5333796,131023494,172597068,537851796,23499889,5769252,2682400,55262214,502950,228781418,171515988]⟩,⟨[fr225,fr1,fr15,fr42,fr2,fr17,fr66,fr44,fr27,fr9,fr227,fr239,fr29,fr246,fr75],[2,5769364,934608,4010192,1436582,3133930,296322,4499166,7279083,18296514,320514,167650,3070123,2514750,4849642]⟩,⟨[fr225,fr1,fr15,fr2,fr66,fr230,fr5,fr6,fr7,fr8,fr9,fr20,fr227,fr237,fr245],[4,11538728,1869216,2777909,592644,21376575,8417920,45003636,19314396,27402786,6056312,4101321,641028,502950,13829925]⟩,⟨[fr225,fr1,fr15,fr17,fr66,fr230,fr27,fr28,fr9,fr20,fr227,fr29,fr237,fr246,fr76],[4,11538728,1869216,14637058,592644,44735166,14558166,23991734,28781760,9782683,641028,6140246,502950,9528666,22725448]⟩,⟨[fr225,fr1,fr15,fr66,fr5,fr6,fr28,fr8,fr20,fr227,fr239,fr246,fr77,fr78,fr132],[206,594244492,96264624,30521166,433522880,269930878,1676865118,884710988,33046407,33012942,57153692,857305380,1962757178,119657226,2814441410]⟩,⟨[fr225,fr1,fr15,fr17,fr66,fr230,fr27,fr28,fr9,fr227,fr239,fr29,fr237,fr77,fr72],[750,2163511500,350478000,6059439780,111120750,640162830,2729656125,1431836050,8587382740,120192750,49675466,1151296125,19789926,2082481430,3573249750]⟩,⟨[fr225,fr1,fr15,fr42,fr2,fr66,fr230,fr27,fr9,fr20,fr227,fr29,fr246,fr73,fr74],[8,23077456,3738432,43658292,45263656,1185288,29116332,29116332,66918196,1786035,1282056,12280492,29116332,2011800,14569572]⟩,⟨[fr225,fr1,fr15,fr42,fr17,fr66,fr230,fr27,fr28,fr9,fr227,fr239,fr29,fr246,fr75],[2,5769364,934608,7696357,3946931,296322,2249583,7279083,813001,18296514,320514,167650,3070123,4764333,4849642]⟩,⟨[fr225,fr1,fr15,fr42,fr2,fr66,fr25,fr4,fr5,fr104,fr247,fr50,fr70,fr251,fr234],[12,34616184,5607648,165864732,133424340,27952244,26174312,3017700,25253760,34171667,1923084,96057340,87348996,227046616,113523308]⟩,⟨[fr225,fr1,fr15,fr42,fr2,fr66,fr25,fr5,fr104,fr247,fr50,fr70,fr251,fr234,fr236],[12,34616184,5607648,158320482,39875640,38011244,36233312,25253760,44230667,1923084,55821340,87348996,307518616,93405308,1508850]⟩,⟨[fr225,fr1,fr15,fr42,fr2,fr66,fr25,fr5,fr104,fr247,fr50,fr70,fr251,fr234,fr237],[6,17308092,2803824,79160241,12393570,21520372,20631406,12626880,22744021,961542,17851670,43674498,151244558,49217404,754425]⟩]
private theorem frk6:FQ.allOk 14 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr225,fr1,fr15,fr42,fr2,fr66,fr4,fr84,fr247,fr88,fr89,fr50,fr135,fr252,fr229],[36,103848552,16822944,298681608,147735420,5333796,4844140,488106408,5769252,177867788,27094427,602263764,268149020,21044800,4208960]⟩,⟨[fr260,fr15,fr31,fr2,fr66,fr25,fr4,fr27,fr101,fr261,fr262,fr185,fr104,fr257,fr263],[12,5607648,28130144,79116896,27952244,26174312,3017700,25253760,36841476,34616184,181540180,59215864,34171667,1923084,113523308]⟩,⟨[fr260,fr15,fr31,fr2,fr66,fr25,fr4,fr27,fr101,fr261,fr262,fr185,fr108,fr264,fr265],[12,5607648,28130144,79116896,27952244,26174312,3017700,25253760,36841476,34616184,181540180,59215864,1436063,1923084,113523308]⟩,⟨[fr260,fr1,fr2,fr66,fr4,fr5,fr185,fr110,fr281,fr118,fr274,fr276,fr92,fr70,fr127],[1,2884682,38763768,148161,251475,2104480,21101495,(-4841073),6676885,467304,160257,6543578,(-4371946),7279083,13822661]⟩,⟨[fr260,fr1,fr31,fr17,fr66,fr25,fr4,fr90,fr27,fr185,fr140,fr281,fr118,fr274,fr282],[2,5769364,8414231,27974983,5137395,4841073,502950,6140246,4208960,6143437,8981588,13353770,934608,320514,28380827]⟩,⟨[fr260,fr1,fr2,fr66,fr25,fr4,fr5,fr6,fr128,fr7,fr185,fr110,fr281,fr129,fr283],[3,8654046,28989593,6988061,6543578,754425,6313440,32746572,26202994,2177833,24014335,(-1436063),20030655,1401912,480771]⟩,⟨[fr260,fr1,fr15,fr31,fr2,fr66,fr25,fr4,fr5,fr185,fr281,fr170,fr299,fr302,fr70],[12,34616184,5607648,104811976,229481680,27952244,26174312,3017700,25253760,96057340,80122620,(-1436063),1923084,113523308,87348996]⟩,⟨[fr260,fr1,fr15,fr2,fr66,fr25,fr4,fr5,fr281,fr173,fr310,fr176,fr70,fr50,fr311],[12,34616184,5607648,133424340,27952244,26174312,3017700,25253760,80122620,(-1436063),1923084,200869316,87348996,96057340,87346008]⟩,⟨[fr260,fr1,fr15,fr31,fr2,fr66,fr25,fr4,fr5,fr281,fr173,fr310,fr70,fr50,fr188],[12,34616184,5607648,200869316,133424340,27952244,26174312,3017700,25253760,80122620,(-1436063),1923084,87348996,96057340,113523308]⟩]
private theorem frk7:FQ.allOk 14 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr15,fr16,fr17,fr3,fr4,fr6,fr8,fr9,fr18,fr19,fr20,fr21,fr22,fr23],[1548,3828292236,595312812,146477952,14015180732,1583630316,133903118,8597374388,8711317868,11030464154,1301782610,11716972290,2427085867,216747864,56971740,248962174]⟩,⟨[fr0,fr1,fr15,fr16,fr17,fr24,fr25,fr26,fr4,fr27,fr28,fr20,fr21,fr22,fr29,fr30],[2,4946114,769138,189248,300728390,306593447,2046034,98088557,494658,7309356,18855695,42018952,280036,8332373,1519538,106420930]⟩,⟨[fr0,fr1,fr15,fr16,fr31,fr17,fr32,fr3,fr26,fr27,fr9,fr20,fr21,fr22,fr29,fr33],[84,207736788,32303796,7948416,121811092,824466456,189159580,85933428,99221378,306992952,1207114056,103615385,11761512,4656802,63820596,10387818]⟩,⟨[fr0,fr1,fr15,fr16,fr17,fr3,fr26,fr5,fr6,fr28,fr8,fr9,fr20,fr21,fr22,fr34],[212,524288084,81528628,20060288,1860275744,216879604,759881986,613720708,1443086536,100259336,1496335004,1127632264,291248201,29683816,26624234,26216874]⟩,⟨[fr0,fr1,fr15,fr16,fr17,fr32,fr3,fr5,fr27,fr8,fr9,fr20,fr21,fr22,fr35,fr36],[84,207736788,32303796,7948416,788600632,44290019,85933428,130659654,112512702,194480250,890822714,103615385,11761512,4656802,158145671,10387818]⟩,⟨[fr0,fr1,fr15,fr16,fr17,fr3,fr26,fr5,fr6,fr28,fr8,fr9,fr20,fr21,fr22,fr37],[212,524288084,81528628,20060288,509859404,216879604,2045992786,613720708,295479976,1401209876,922531724,375752104,340714001,29683816,51357134,26216874]⟩,⟨[fr0,fr1,fr15,fr16,fr17,fr3,fr26,fr5,fr6,fr28,fr8,fr9,fr20,fr21,fr22,fr38],[212,524288084,81528628,20060288,900639224,216879604,1798663786,613720708,354838936,1040109536,952211204,722012704,311034521,29683816,36517394,26216874]⟩,⟨[fr0,fr1,fr15,fr16,fr31,fr17,fr32,fr3,fr4,fr39,fr40,fr8,fr9,fr20,fr21,fr23],[1548,3828292236,595312812,146477952,8069176401,31455316144,3647795889,1583630316,76931378,56971740,1301782610,2459956759,25351001664,2427085867,216747864,248962174]⟩,⟨[fr0,fr1,fr15,fr16,fr31,fr17,fr24,fr32,fr3,fr40,fr8,fr9,fr20,fr21,fr41,fr23],[108,267090156,41533452,10219392,649602016,2692905042,305530758,147658344,110485836,133557660,107521464,1907818824,192522287,15121944,3114026,17369454]⟩,⟨[fr0,fr1,fr15,fr16,fr42,fr2,fr3,fr26,fr5,fr6,fr28,fr8,fr20,fr21,fr41,fr30],[4,9892228,1538276,378496,6261764,26541692,4092068,39980852,11579636,9451104,27121248,19344264,14073559,560072,329772,44927432]⟩,⟨[fr0,fr1,fr15,fr16,fr31,fr2,fr17,fr32,fr3,fr26,fr27,fr9,fr20,fr21,fr29,fr33],[4,9892228,1538276,378496,2917746,9313604,33938248,9451104,4092068,4946580,14618712,54820592,4490561,560072,3039076,494658]⟩,⟨[fr0,fr1,fr15,fr16,fr42,fr2,fr17,fr3,fr26,fr5,fr6,fr8,fr9,fr20,fr21,fr34],[4,9892228,1538276,378496,7417470,19206764,23160976,4092068,14839740,11579636,29237424,29237424,15247952,4490561,560072,494658]⟩,⟨[fr0,fr1,fr15,fr16,fr17,fr43,fr3,fr5,fr44,fr27,fr7,fr9,fr20,fr21,fr35,fr36],[4,9892228,1538276,378496,14161528,4800,4092068,1615326,2608390,9964310,9308804,39985652,4490561,560072,7417470,494658]⟩,⟨[fr0,fr1,fr15,fr16,fr17,fr3,fr27,fr28,fr9,fr20,fr21,fr41,fr29,fr37,fr52,fr53],[13076,32337693332,5028624244,1237303424,95612068708,13376970292,47788569528,30675789956,140034218248,12600434649,1830875368,1186624064,9934739444,222492012,770782212,55528576896]⟩,⟨[fr0,fr1,fr15,fr16,fr3,fr26,fr27,fr9,fr20,fr21,fr41,fr29,fr37,fr63,fr64,fr65],[10500,25967098500,4037974500,993552000,10741678500,36820879320,38374119000,86375331000,6517960285,1470189000,555583108,7977574500,215917908,498369360,27881193300,52504520920]⟩,⟨[fr0,fr1,fr15,fr16,fr17,fr3,fr27,fr28,fr9,fr20,fr21,fr41,fr29,fr37,fr71,fr72],[12,29676684,4614828,1135488,210048528,12276204,43856136,54824880,176326488,9074723,1680216,879392,9117228,164886,73244350,58032792]⟩,⟨[fr0,fr1,fr15,fr16,fr42,fr2,fr17,fr3,fr44,fr27,fr9,fr21,fr41,fr29,fr64,fr75],[1,2473057,384569,94624,2428886,1460167,327870,1023017,2362776,3654678,8390157,140018,82443,759769,1236645,2841701]⟩,⟨[fr0,fr1,fr15,fr16,fr2,fr3,fr26,fr5,fr6,fr7,fr8,fr9,fr20,fr21,fr38,fr62],[4,9892228,1538276,378496,3917541,4092068,21024165,11579636,44860726,18997958,27550096,5354792,4490561,560072,494658,13601895]⟩,⟨[fr0,fr1,fr15,fr16,fr17,fr3,fr26,fr27,fr28,fr9,fr20,fr21,fr29,fr38,fr64,fr76],[16,39568912,6153104,1513984,58170500,16368272,177192768,58474848,93813164,113798220,41057007,2240288,12156304,1978632,38688528,92379052]⟩,⟨[fr0,fr1,fr15,fr16,fr17,fr3,fr27,fr28,fr9,fr21,fr41,fr29,fr64,fr77,fr78,fr79],[46,113760622,17690174,4352704,266757617,47058782,168115188,168317877,427626082,6440828,5876321,34949374,88144815,214075966,6251829,16348884]⟩,⟨[fr0,fr1,fr15,fr16,fr42,fr2,fr3,fr27,fr28,fr9,fr21,fr41,fr29,fr38,fr77,fr80],[16,39568912,6153104,1513984,58416257,92315452,16368272,58474848,40922160,111158472,2240288,1154202,12156304,247329,48764936,77377056]⟩,⟨[fr0,fr1,fr15,fr16,fr42,fr2,fr3,fr26,fr27,fr9,fr20,fr21,fr29,fr64,fr73,fr74],[4,9892228,1538276,378496,21471248,22546492,4092068,14618712,14618712,32904888,1484925,560072,3039076,14618712,989316,7763776]⟩,⟨[fr0,fr1,fr15,fr16,fr42,fr2,fr17,fr3,fr5,fr27,fr8,fr9,fr21,fr41,fr64,fr75],[1,2473057,384569,94624,2428886,1460167,5053422,1023017,1603007,1291902,2362776,8390157,140018,82443,1236645,2841701]⟩,⟨[fr100,fr15,fr16,fr42,fr2,fr66,fr25,fr4,fr6,fr27,fr101,fr102,fr103,fr104,fr97,fr105],[12,4614828,1135488,163127808,34209760,12864908,25141112,2967948,78630424,34738908,96864880,29676684,183111856,36760985,1680216,112853384]⟩,⟨[fr100,fr15,fr16,fr42,fr2,fr24,fr66,fr25,fr4,fr27,fr101,fr102,fr106,fr107,fr108,fr109],[12,4614828,1135488,92869336,225693568,78630424,12864908,25141112,2967948,34738908,18234456,29676684,42594912,70258472,1183331,1680216]⟩,⟨[fr100,fr1,fr42,fr2,fr66,fr25,fr4,fr5,fr6,fr101,fr110,fr126,fr118,fr122,fr123,fr127],[3,7419171,12568606,36765786,3216227,6285278,741987,8684727,2288152,24216220,(-1183331),18067899,1153707,283872,420054,28213346]⟩,⟨[fr100,fr1,fr2,fr3,fr4,fr44,fr27,fr128,fr7,fr110,fr126,fr129,fr130,fr131,fr50,fr132],[1,2473057,15998635,1023017,247329,12075746,2894909,650,1518238,(-4584629),6022633,384569,94624,140018,16452444,6285278]⟩,⟨[fr100,fr1,fr42,fr17,fr66,fr25,fr4,fr5,fr110,fr126,fr129,fr130,fr131,fr72,fr70,fr133],[1,2473057,13593984,10736824,5774300,6797317,247329,2894909,9010005,6022633,384569,94624,140018,14106673,7309356,1851411]⟩,⟨[fr100,fr1,fr42,fr66,fr25,fr4,fr5,fr44,fr110,fr126,fr129,fr130,fr131,fr50,fr70,fr134],[3,7419171,12568606,3216227,6285278,741987,8684727,28213346,(-1183331),18067899,1153707,283872,420054,24216220,21928068,36765786]⟩,⟨[fr100,fr1,fr42,fr2,fr3,fr4,fr84,fr128,fr110,fr126,fr129,fr130,fr131,fr50,fr135,fr91],[1,2473057,13593984,3922889,1023017,247329,6285278,7309356,1700649,6022633,384569,94624,140018,16452444,13594634,2894909]⟩,⟨[fr100,fr1,fr42,fr2,fr66,fr25,fr4,fr5,fr110,fr126,fr129,fr130,fr131,fr92,fr70,fr139],[3,7419171,12568606,36765786,3216227,6285278,741987,8684727,(-1183331),18067899,1153707,283872,420054,24216220,21928068,28213346]⟩,⟨[fr100,fr1,fr15,fr42,fr2,fr66,fr25,fr4,fr5,fr126,fr173,fr13,fr174,fr176,fr50,fr70],[12,29676684,4614828,163127808,147063144,12864908,25141112,2967948,34738908,72271596,(-1183331),1135488,1680216,112853384,96864880,87712272]⟩]
private theorem frk8:FQ.allOk 15 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr225,fr1,fr15,fr2,fr32,fr66,fr5,fr6,fr7,fr240,fr8,fr20,fr227,fr239,fr236,fr241],[300,865404600,140191200,2200766020,2961321610,44448300,631344000,4288722860,1453583060,2747518560,2509432350,297592355,48077100,2001344,34719234,2747518560]⟩,⟨[fr225,fr1,fr15,fr66,fr242,fr44,fr27,fr243,fr20,fr227,fr239,fr29,fr236,fr244,fr50,fr51],[300,865404600,140191200,44448300,453415260,3963015410,1091862450,2747518560,297592355,48077100,2001344,460518450,34719234,453415260,5018864700,3440546030]⟩,⟨[fr225,fr1,fr15,fr66,fr5,fr242,fr6,fr7,fr28,fr8,fr20,fr227,fr239,fr236,fr244,fr245],[300,865404600,140191200,44448300,631344000,2241216395,2007056090,693027470,1521111180,1748876760,297592355,48077100,2001344,34719234,2241216395,2747518560]⟩,⟨[fr225,fr1,fr15,fr42,fr2,fr66,fr4,fr5,fr240,fr247,fr89,fr50,fr70,fr231,fr241,fr250],[4,11538728,1869216,55288244,70649092,592644,1005900,8417920,26174312,641028,18435959,66918196,29116332,26174312,26174312,81464956]⟩,⟨[fr256,fr15,fr31,fr2,fr17,fr14,fr66,fr25,fr4,fr5,fr226,fr102,fr103,fr257,fr258,fr259],[5,2336520,36394170,23352088,2227896,10458182,19176764,18435959,1257375,10522400,12131805,14423410,45521759,801285,9651400,22589987]⟩,⟨[fr256,fr15,fr31,fr2,fr17,fr14,fr66,fr25,fr4,fr5,fr226,fr102,fr103,fr104,fr257,fr259],[5,2336520,36394170,27212648,9949016,16249022,21107044,20366239,1257375,10522400,12131805,14423410,37800639,2412850,801285,28380827]⟩,⟨[fr256,fr15,fr31,fr2,fr14,fr66,fr4,fr5,fr226,fr102,fr103,fr185,fr266,fr267,fr264,fr268],[4,1869216,20313314,50404676,9693795,10274790,1005900,8417920,9705444,11538728,23629666,18484168,9682146,6844967,641028,19399239]⟩,⟨[fr260,fr1,fr31,fr2,fr66,fr25,fr4,fr27,fr101,fr262,fr185,fr110,fr12,fr271,fr269,fr272],[6,17308092,14065072,39558448,13976122,13087156,1508850,12626880,18420738,73461998,29607932,(-2872126),2803824,28380827,961542,28380827]⟩,⟨[fr260,fr1,fr31,fr2,fr66,fr25,fr4,fr27,fr101,fr262,fr185,fr110,fr273,fr118,fr16,fr272],[6,17308092,14065072,39558448,13976122,13087156,1508850,12626880,18420738,73461998,29607932,(-2872126),28380827,2803824,961542,28380827]⟩,⟨[fr260,fr1,fr31,fr2,fr66,fr4,fr27,fr262,fr110,fr275,fr118,fr274,fr272,fr276,fr50,fr29],[2,5769364,14557668,7679224,296322,502950,7279083,41936874,(-9682146),13822661,934608,320514,13822661,13087156,33459098,3070123]⟩,⟨[fr260,fr2,fr66,fr25,fr4,fr5,fr6,fr128,fr185,fr110,fr147,fr285,fr286,fr287,fr272,fr288],[6,55801353,13976122,13087156,1508850,12626880,35047008,39360753,43673004,(-2872126),2177833,2803824,7692918,961542,7611534,(-17308092)]⟩,⟨[fr260,fr31,fr2,fr66,fr4,fr27,fr101,fr185,fr110,fr140,fr285,fr287,fr272,fr289,fr290,fr291],[6,14065072,39558448,888966,1508850,12626880,18420738,29607932,(-29046438),13087156,2803824,961542,28380827,(-1923554),5769364,20769293]⟩,⟨[fr260,fr2,fr66,fr25,fr4,fr5,fr6,fr128,fr7,fr185,fr110,fr287,fr289,fr290,fr292,fr293],[3,28989593,6988061,6543578,754425,6313440,32746572,26202994,2177833,24014335,(-1436063),480771,(-961777),2884682,1401912,2403855]⟩,⟨[fr260,fr2,fr66,fr25,fr4,fr5,fr6,fr128,fr7,fr261,fr185,fr110,fr285,fr287,fr272,fr158],[3,28989593,6988061,6543578,754425,6313440,17523504,18591460,2177833,4807587,24014335,(-1436063),1401912,480771,3805767,3846459]⟩,⟨[fr256,fr1,fr17,fr14,fr66,fr25,fr4,fr5,fr226,fr103,fr185,fr166,fr294,fr168,fr12,fr295],[12,34616184,314765464,64440380,101542360,99764428,3017700,25253760,29116332,106990804,87346008,127213636,(-93556712),35358995,5607648,1923084]⟩,⟨[fr256,fr1,fr15,fr2,fr66,fr4,fr6,fr27,fr226,fr103,fr298,fr294,fr170,fr299,fr300,fr301],[2,5769364,934608,4293710,15811740,502950,1144540,4208960,2428262,7018172,7757709,(-10185971),1458318,320514,22315377,24259310]⟩,⟨[fr256,fr1,fr15,fr31,fr2,fr66,fr25,fr4,fr90,fr101,fr103,fr294,fr170,fr299,fr91,fr252],[20,57693640,9346080,145576680,108850592,84428176,81464956,5029500,136850504,8731156,93508916,(-113523308),16527113,3205140,42089600,113523308]⟩,⟨[fr256,fr1,fr31,fr2,fr17,fr14,fr66,fr25,fr4,fr5,fr226,fr103,fr294,fr172,fr12,fr16],[20,57693640,145576680,108850592,39796064,64996088,84428176,81464956,5029500,42089600,48527220,93508916,(-113523308),16527113,9346080,3205140]⟩,⟨[fr256,fr1,fr15,fr2,fr66,fr5,fr238,fr185,fr294,fr126,fr173,fr310,fr70,fr92,fr312,fr188],[4,11538728,1869216,171170384,592644,8417920,1005900,131704192,38245112,103197764,(-6852873),641028,29116332,(-64785996),37239212,101582956]⟩,⟨[fr256,fr1,fr15,fr31,fr2,fr66,fr25,fr4,fr90,fr101,fr103,fr294,fr173,fr310,fr91,fr252],[20,57693640,9346080,145576680,108850592,84428176,81464956,5029500,136850504,8731156,93508916,(-113523308),16527113,3205140,42089600,113523308]⟩,⟨[fr256,fr1,fr42,fr17,fr14,fr66,fr4,fr226,fr313,fr190,fr126,fr191,fr12,fr314,fr229,fr315],[108,311545656,820144488,4270442992,286383272,16001388,14532420,219957388,147735420,1464319224,130161900,(-256977771),50468832,17307756,12626880,1817128380]⟩,⟨[fr256,fr1,fr31,fr2,fr66,fr238,fr226,fr185,fr313,fr294,fr126,fr191,fr12,fr314,fr229,fr208],[324,934636968,184517440,3788566608,48004164,43597260,659872164,4760501712,1780998832,4916124792,4871564996,(-858127833),151406496,51923268,37880640,572677644]⟩,⟨[fr256,fr1,fr17,fr14,fr66,fr27,fr294,fr190,fr126,fr191,fr12,fr314,fr29,fr316,fr317,fr315],[20,57693640,530771872,41311900,2963220,72790830,1712884,211871392,136963468,(-49352865),9346080,3205140,30701230,17877284,2514750,181331248]⟩,⟨[fr256,fr1,fr66,fr27,fr185,fr294,fr126,fr191,fr12,fr314,fr29,fr318,fr317,fr208,fr50,fr319],[124,357700568,18371964,451303146,516374108,2016711336,4861356412,(-794477063),57945696,19871868,190347626,1372307536,64440380,986106228,1558089968,97697860]⟩,⟨[fr256,fr1,fr31,fr2,fr66,fr27,fr294,fr126,fr191,fr12,fr314,fr29,fr318,fr208,fr50,fr320],[4,11538728,58231668,70649092,592644,14558166,13087156,52881852,(-4841073),1869216,641028,6140246,13087156,42203488,66918196,1005900]⟩,⟨[fr256,fr1,fr2,fr66,fr5,fr185,fr294,fr126,fr191,fr12,fr314,fr317,fr208,fr92,fr312,fr70],[4,11538728,180223484,592644,8417920,130698292,46292312,119292164,(-9870573),1869216,641028,502950,101582956,(-63780096),41262812,29116332]⟩,⟨[fr256,fr1,fr2,fr14,fr66,fr27,fr313,fr294,fr126,fr191,fr12,fr314,fr29,fr321,fr322,fr50],[36,103848552,219612898,40492494,5333796,131023494,197639934,507161808,464131740,(-88835157),16822944,5769252,55262214,92871986,4526550,785666750]⟩,⟨[fr256,fr1,fr31,fr17,fr66,fr27,fr185,fr313,fr294,fr126,fr191,fr12,fr314,fr29,fr323,fr324],[12,34616184,174574628,9510264,1777932,43674498,210264852,119613476,316756932,235182580,(-44700219),5607648,1923084,18420738,57171996,3017700]⟩,⟨[fr256,fr1,fr15,fr31,fr66,fr5,fr238,fr27,fr226,fr185,fr313,fr294,fr190,fr126,fr216,fr325],[12,34616184,5607648,107179328,1777932,11033976,3017700,14219784,19636476,12955536,29771156,72694692,42040644,106427380,20558619,1923084]⟩,⟨[fr256,fr1,fr15,fr31,fr66,fr5,fr238,fr27,fr226,fr185,fr313,fr294,fr190,fr126,fr264,fr218],[12,34616184,5607648,107179328,1777932,11033976,3017700,14219784,19636476,12955536,29771156,72694692,42040644,106427380,1923084,20558619]⟩,⟨[fr256,fr15,fr31,fr2,fr66,fr25,fr4,fr5,fr6,fr226,fr313,fr294,fr190,fr326,fr152,fr327],[42,19626768,350370364,276478740,107885295,101662533,10561950,88388160,265797864,190506450,44659336,(-56528442),26371119,(-132421702),(-121156644),6730794]⟩,⟨[fr256,fr15,fr31,fr2,fr66,fr25,fr4,fr5,fr6,fr226,fr313,fr294,fr190,fr153,fr154,fr327],[42,19626768,350370364,276478740,107885295,101662533,10561950,88388160,265797864,190506450,44659336,(-56528442),26371119,(-92036154),40385548,6730794]⟩]
private theorem frk9:FQ.allOk 15 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr256,fr15,fr31,fr2,fr17,fr14,fr66,fr25,fr4,fr5,fr226,fr294,fr190,fr328,fr158,fr327],[6,2803824,43673004,45876868,38382200,6277136,15412185,14523219,1508850,12626880,14558166,(-20835302),16527113,1609294,17308092,961542]⟩]
private theorem frk10:FQ.allOk 15 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr0,fr1,fr15,fr16,fr2,fr17,fr32,fr3,fr5,fr6,fr45,fr8,fr20,fr21,fr41,fr37,fr46],[300,741917100,115370700,28387200,3629008680,2861039620,2875649710,306905100,868472700,5603966020,2661608160,3898386410,325446155,42005400,2269184,33695574,2661608160]⟩,⟨[fr0,fr1,fr15,fr16,fr3,fr47,fr44,fr27,fr48,fr20,fr21,fr41,fr29,fr37,fr49,fr50,fr51],[300,741917100,115370700,28387200,306905100,483700260,3898386410,1096403400,2661608160,325446155,42005400,2269184,227930700,33695574,483700260,4935733200,3414967130]⟩,⟨[fr0,fr1,fr15,fr16,fr2,fr3,fr5,fr47,fr44,fr6,fr8,fr20,fr21,fr41,fr37,fr49,fr62],[300,741917100,115370700,28387200,753358970,306905100,868472700,1437824855,1430519810,2742926400,2467866600,325446155,42005400,2269184,33695574,1437824855,2661608160]⟩,⟨[fr94,fr15,fr16,fr42,fr2,fr43,fr66,fr25,fr4,fr5,fr6,fr40,fr95,fr96,fr97,fr98,fr99],[5,1922845,473120,67969920,27364538,5526283,11915614,17030699,1236645,14474545,5871492,14139424,12365285,50075664,700090,14246065,19665707]⟩,⟨[fr94,fr15,fr16,fr42,fr2,fr17,fr43,fr66,fr25,fr4,fr5,fr40,fr95,fr96,fr104,fr97,fr99],[20,7691380,1892480,271879680,132251856,37758752,64124344,59059308,79519648,4946580,57898180,48729040,49461140,154715248,14246065,2800360,112853384]⟩,⟨[fr100,fr1,fr42,fr2,fr66,fr25,fr4,fr5,fr6,fr101,fr103,fr110,fr12,fr111,fr115,fr113,fr116],[3,7419171,40781952,8552440,3216227,6285278,741987,8684727,2288152,24216220,38358793,(-1183331),1153707,283872,14106673,420054,14106673]⟩,⟨[fr100,fr1,fr42,fr2,fr66,fr25,fr4,fr5,fr6,fr101,fr103,fr110,fr120,fr118,fr13,fr119,fr116],[3,7419171,40781952,8552440,3216227,6285278,741987,8684727,2288152,24216220,38358793,(-1183331),14106673,1153707,283872,420054,14106673]⟩,⟨[fr100,fr1,fr42,fr24,fr66,fr25,fr4,fr27,fr101,fr103,fr110,fr124,fr118,fr122,fr123,fr116,fr125],[3,7419171,68991998,19657606,3216227,6285278,741987,8684727,4558614,94778885,(-1183331),28211696,1153707,283872,420054,28211696,28210046]⟩,⟨[fr100,fr42,fr2,fr66,fr25,fr4,fr5,fr27,fr7,fr110,fr147,fr148,fr149,fr150,fr151,fr116,fr152],[3,31752414,20660550,3216227,6285278,741987,2235462,6449265,9029538,(-1183331),12108110,1153707,283872,3502668,420054,3537849,(-7419171)]⟩,⟨[fr100,fr42,fr2,fr3,fr4,fr5,fr6,fr101,fr110,fr140,fr148,fr149,fr151,fr116,fr153,fr154,fr155],[3,40781952,5483389,3069051,741987,8684727,2288152,24216220,(-13753887),6285278,1153707,283872,420054,14106673,(-1029611),2473057,10568824]⟩,⟨[fr100,fr2,fr3,fr4,fr44,fr27,fr128,fr7,fr110,fr149,fr151,fr153,fr154,fr156,fr157,fr50,fr132],[3,47995905,3069051,741987,36227238,8684727,1950,4554714,(-13753887),283872,420054,(-1029611),2473057,1153707,2384142,49357332,18855834]⟩,⟨[fr100,fr42,fr17,fr66,fr25,fr4,fr5,fr110,fr149,fr151,fr153,fr154,fr156,fr157,fr72,fr70,fr133],[3,40781952,32210472,17322900,20391951,741987,8684727,27030015,283872,420054,(-1029611),2473057,1153707,2384142,42320019,21928068,5554233]⟩,⟨[fr100,fr42,fr66,fr25,fr4,fr5,fr44,fr110,fr149,fr151,fr153,fr154,fr156,fr157,fr50,fr70,fr134],[3,12568606,3216227,6285278,741987,8684727,28213346,(-1183331),283872,420054,(-1029611),2473057,1153707,2384142,24216220,21928068,36765786]⟩,⟨[fr100,fr42,fr2,fr3,fr4,fr84,fr128,fr110,fr149,fr151,fr153,fr154,fr156,fr157,fr50,fr135,fr91],[3,40781952,11768667,3069051,741987,18855834,21928068,5101947,283872,420054,(-1029611),2473057,1153707,2384142,49357332,40783902,8684727]⟩,⟨[fr100,fr42,fr2,fr66,fr25,fr4,fr5,fr110,fr149,fr151,fr153,fr154,fr156,fr157,fr92,fr70,fr139],[3,12568606,36765786,3216227,6285278,741987,8684727,(-1183331),283872,420054,(-1029611),2473057,1153707,2384142,24216220,21928068,28213346]⟩,⟨[fr100,fr42,fr2,fr66,fr25,fr4,fr5,fr27,fr7,fr102,fr110,fr147,fr148,fr149,fr151,fr116,fr158],[3,31752414,20660550,3216227,6285278,741987,2235462,6449265,9029538,3916503,(-1183331),12108110,1153707,283872,420054,3537849,3502668]⟩,⟨[fr94,fr1,fr16,fr42,fr17,fr66,fr4,fr5,fr27,fr40,fr96,fr165,fr166,fr167,fr168,fr12,fr169],[4,9892228,378496,35835396,13700826,32989012,989316,4983587,6596049,5348442,23687432,18540540,6591526,(-23888982),4685641,1538276,560072]⟩,⟨[fr94,fr1,fr15,fr16,fr42,fr2,fr17,fr66,fr4,fr5,fr27,fr40,fr96,fr165,fr167,fr170,fr171],[20,49461140,7691380,1892480,192360032,52732208,22363448,138578956,4946580,34805224,23092956,33333736,105254108,79519648,(-112853384),16836679,2800360]⟩,⟨[fr94,fr1,fr42,fr2,fr17,fr66,fr4,fr5,fr27,fr40,fr96,fr165,fr167,fr172,fr12,fr111,fr119],[20,49461140,192360032,52732208,22363448,138578956,4946580,34805224,23092956,33333736,105254108,79519648,(-112853384),16836679,7691380,1892480,2800360]⟩,⟨[fr94,fr1,fr15,fr42,fr17,fr66,fr4,fr5,fr6,fr40,fr96,fr165,fr167,fr173,fr13,fr174,fr175],[4,9892228,1538276,35835396,20292352,32989012,989316,11579636,6582480,11939968,36870484,18540540,(-30480508),4685641,378496,560072,13183052]⟩,⟨[fr94,fr1,fr15,fr42,fr2,fr66,fr25,fr4,fr90,fr96,fr167,fr173,fr13,fr174,fr50,fr91,fr177],[20,49461140,7691380,271879680,132251856,59059308,79519648,4946580,146187120,105254108,(-112853384),16836679,1892480,2800360,10970288,57898180,112853384]⟩,⟨[fr94,fr1,fr15,fr2,fr3,fr5,fr39,fr185,fr167,fr186,fr173,fr13,fr174,fr92,fr187,fr70,fr188],[4,9892228,1538276,85320644,4092068,11579636,989316,45919348,37012904,98116340,(-6563261),378496,560072,19890428,36023588,29237424,99305968]⟩,⟨[fr94,fr1,fr16,fr42,fr43,fr3,fr4,fr40,fr189,fr167,fr190,fr186,fr191,fr12,fr192,fr50,fr23],[108,267090156,10219392,784069150,52523854,110485836,9342078,205238636,597233852,1620786336,100190928,1503081628,(-297479523),41533452,15121944,1170861604,17369454]⟩,⟨[fr94,fr1,fr16,fr17,fr24,fr3,fr27,fr167,fr186,fr191,fr12,fr192,fr29,fr193,fr194,fr195,fr196],[12,29676684,1135488,1223032788,1228091684,12276204,43856136,664831368,1401934332,(-264601767),4614828,1680216,9117228,221613056,192370432,25084788,47201628]⟩,⟨[fr94,fr1,fr16,fr43,fr27,fr189,fr167,fr186,fr191,fr12,fr192,fr50,fr29,fr194,fr195,fr197,fr198],[1076,2661009332,101815424,6481552472,3932433528,705590208,3527251640,10712495556,(-2164530401),413796244,150659368,10742061456,817511444,6960768288,93126520,79872964,1100766292]⟩,⟨[fr94,fr1,fr16,fr42,fr43,fr3,fr27,fr189,fr167,fr186,fr191,fr12,fr192,fr50,fr29,fr197,fr199],[12,29676684,1135488,123367984,43856136,103207008,43856136,39759824,75423336,64078972,(-13753887),4614828,1680216,197429328,9117228,2967948,90930804]⟩,⟨[fr94,fr1,fr16,fr42,fr2,fr3,fr27,fr189,fr206,fr186,fr191,fr12,fr192,fr50,fr29,fr207,fr208],[20,49461140,1892480,150849684,46568020,20460340,73093560,8244300,54820592,306757828,(-47656045),7691380,2800360,378514680,15195380,2473290,102076112]⟩,⟨[fr94,fr1,fr16,fr17,fr24,fr3,fr27,fr185,fr189,fr167,fr186,fr191,fr12,fr192,fr29,fr209,fr210],[12,29676684,1135488,9413364,74977768,12276204,43856136,131864924,118242020,311533008,222369532,(-43433367),4614828,1680216,9117228,58032792,2967948]⟩,⟨[fr94,fr1,fr16,fr42,fr2,fr3,fr5,fr167,fr190,fr186,fr191,fr12,fr192,fr92,fr187,fr70,fr195],[12,29676684,1135488,163127808,48577400,12276204,34738908,35476328,99305968,143224252,(-28593627),4614828,1680216,(-199794544),20636588,87712272,1483974]⟩,⟨[fr94,fr1,fr15,fr16,fr42,fr17,fr3,fr5,fr39,fr27,fr40,fr189,fr167,fr190,fr186,fr216,fr217],[12,29676684,4614828,1135488,141261940,58744308,12276204,6082458,2967948,28656450,10133124,18897920,49528584,61510128,95737084,19689783,1680216]⟩,⟨[fr94,fr1,fr15,fr16,fr42,fr17,fr3,fr5,fr39,fr27,fr40,fr189,fr167,fr190,fr186,fr109,fr218],[12,29676684,4614828,1135488,141261940,58744308,12276204,6082458,2967948,28656450,10133124,18897920,49528584,61510128,95737084,1680216,19689783]⟩,⟨[fr94,fr15,fr16,fr42,fr2,fr66,fr4,fr5,fr27,fr40,fr189,fr165,fr167,fr190,fr219,fr220,fr221],[42,16151898,3974208,444389734,245456706,149587704,10387818,83154522,38431656,76709880,30280385,96277209,(-82145934),57295983,(-136331216),(-103868394),5880756]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr94,fr15,fr16,fr42,fr2,fr66,fr4,fr5,fr27,fr40,fr189,fr165,fr167,fr190,fr222,fr223,fr221],[42,16151898,3974208,444389734,245456706,149587704,10387818,83154522,38431656,76709880,30280385,96277209,(-82145934),57295983,(-101708418),34622798,5880756]⟩,⟨[fr94,fr15,fr16,fr42,fr2,fr66,fr4,fr5,fr27,fr40,fr189,fr165,fr167,fr190,fr224,fr158,fr221],[42,16151898,3974208,444389734,245456706,149587704,10387818,83154522,38431656,76709880,30280385,96277209,(-82145934),57295983,32462822,103868394,5880756]⟩,⟨[fr256,fr1,fr31,fr2,fr17,fr14,fr66,fr25,fr4,fr5,fr226,fr103,fr110,fr12,fr115,fr269,fr270],[20,57693640,145576680,108850592,39796064,64996088,84428176,81464956,5029500,42089600,48527220,93508916,66108452,9346080,28380827,3205140,28380827]⟩,⟨[fr256,fr1,fr31,fr2,fr17,fr14,fr66,fr25,fr4,fr5,fr226,fr103,fr110,fr120,fr118,fr16,fr270],[20,57693640,145576680,108850592,39796064,64996088,84428176,81464956,5029500,42089600,48527220,93508916,66108452,28380827,9346080,3205140,28380827]⟩,⟨[fr256,fr1,fr31,fr2,fr17,fr14,fr66,fr25,fr4,fr5,fr226,fr103,fr110,fr124,fr118,fr274,fr270],[20,57693640,145576680,108850592,39796064,64996088,84428176,81464956,5029500,42089600,48527220,93508916,66108452,28380827,9346080,3205140,28380827]⟩,⟨[fr256,fr1,fr31,fr66,fr4,fr90,fr226,fr103,fr185,fr110,fr124,fr118,fr274,fr116,fr276,fr50,fr229],[18,51924276,126475228,2666898,2422070,78411494,10522400,545790266,15066184,(-171318514),166493549,8411472,2884626,166493549,244053204,275543298,2104480]⟩,⟨[fr256,fr31,fr2,fr17,fr14,fr66,fr25,fr4,fr5,fr226,fr128,fr102,fr140,fr148,fr150,fr284,fr270],[18,131019012,90743820,9336844,59700098,46236555,43569657,4526550,37880640,31638310,18054282,51924276,26137947,8411472,114417162,2884626,22834602]⟩]
private theorem frk12:FQ.allOk 16 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr94,fr1,fr42,fr2,fr43,fr66,fr25,fr4,fr6,fr27,fr40,fr96,fr110,fr12,fr111,fr112,fr113,fr114],[10,24730570,135939840,66125928,50941548,29529654,39759824,2473290,1260052,28949090,5485144,52627054,33673358,3845690,946240,14106673,1400180,14106673]⟩,⟨[fr94,fr1,fr42,fr2,fr43,fr66,fr25,fr4,fr6,fr27,fr40,fr96,fr110,fr117,fr118,fr13,fr119,fr114],[10,24730570,135939840,66125928,50941548,29529654,39759824,2473290,1260052,28949090,5485144,52627054,33673358,14106673,3845690,946240,1400180,14106673]⟩,⟨[fr94,fr1,fr42,fr2,fr43,fr66,fr25,fr4,fr6,fr27,fr40,fr96,fr110,fr121,fr118,fr122,fr123,fr114],[10,24730570,135939840,66125928,50941548,29529654,39759824,2473290,1260052,28949090,5485144,52627054,33673358,14106673,3845690,946240,1400180,14106673]⟩,⟨[fr94,fr42,fr2,fr17,fr43,fr66,fr25,fr4,fr5,fr40,fr7,fr95,fr140,fr141,fr142,fr143,fr144,fr114],[6,72308532,35973408,838204,16769204,7615785,13753887,1483974,17369454,11533588,9255372,14838342,8250933,2307414,567744,35308128,840108,7075698]⟩]
private theorem frk13:FQ.allOk 17 frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointF32_0_63:Rules53 .f 32 ⟨18540540,17517523,-16452444,4584629,9010005,-13594034,-1700649,0,2473057,50,247329,2894909,-6022633,0,384569,94624,140018⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 0 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.pay.pos un ezr erz az hz.hw t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.so h.limit h.pay.pos ut ez t0 y0 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.limit ut erz t0 y0 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz t0 y0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.pay.pole.1 ut ezr erz t0 y0 d0x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz t0 y0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz t0 y0 d0x0 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.pay.pos h.pay.floor av ezr erz t0 y0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi av ezr erz t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.limit ut erz t0 y0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz t0 y0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.pay.pole.1 re ut ue erz t0 y0 d1x2 d1x3
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.pay.pole.1 un ay ezr t0 y0 d0x0 d1x3 d2x0
     ·rcases step53 p (62) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ζ h.q.hc h.q.hL h.q.hX h.bi h.oddLimit re ut ar t0 y0 d0x0 d1x0 d1x3 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi ut ez erz t0 y0 d0x0 d1x0 d1x3 d3x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 0 h.q.he.1 h.q.hv.2 t0 d0x0 d1x3 d3x0 d4x0 d4x1 vr
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 h.oddLimit re un ezr t0 y0 d0x0 d1x3 d2x0 d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 14 ζ h.q.hc h.q.hL h.q.hX h.bi h.limit ut erz t0 y0 d0x0 d1x0 d1x3 d3x0 d4x0 d5x0
        ·rcases step53 p (88) with d6x0|d6x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 1 h.q.hv.1 ez t0 d0x0 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi ut ez erz t0 y0 d0x0 d1x0 d1x3 d5x0 d7x0
         ·rcases step53 k (9) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi re ut ez erz y0 d1x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi re ut erz y0 d0x0 d1x0 d4x0 d7x0
    ·rcases step53 a (2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 un ue ezr erz t0 y0 d1x3 d2x0
     ·rcases step53 k (8) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.limit ut ez erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·rcases step53 p (88) with d4x0|d4x0
       ·rcases step53 r (1) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi ut ez erz y0 d0x0 d1x0 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi ut ez erz y0 d0x0 d1x0 d1x3 d3x0 d5x0
       ·rcases step53 k (9) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit ut erz t0 y0 d1x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ezr erz y0 d0x0 d2x0 d5x0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 0 h.q.hv.1 ez kwz tf d0x0
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz y0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 y0 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos um uk y0 d0x0 d1x0 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos h.pay.pole.1 kz y0 d0x0 d1x0 d2x0 d2x5 ve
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 un av cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 23 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos un ut uv cm hg z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 23 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos un ut uv cm hg z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 24 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv cm gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk wax0 wax1 wax2 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.pay.pos ut uv hg hk wax0 wax1 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 25 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hk g0x0 wax1 wax2 wax3 d1x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 26 ζ h.q.hc h.q.hi h.bi h.pay.pos re ut ur ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 27 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 28 ζ h.q.hc h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 re hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d2x1
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 30 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av ue cm hs lmu xmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ue hk rv lmu xmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 9 ζ h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un uv hk hs lmu xmu y d0x0 d1x0 d1x1 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 10 ζ h.q.hi h.bi h.pay.pos re ut ur ue hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 11 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 12 ζ h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 re hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 13 ζ h.q.he.2 h.q.hi h.bi h.pay.pos uk ur hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0 d5x1
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 14 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 15 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ue cm hk rv lmu xmu y d0x0 d1x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 18 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 1 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 21 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.pay.pos av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x1
     ·rcases step53 p (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 23 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi ut high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x2 d1x3 d2x0
      ·rcases step53 b (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 24 ζ h.q.hc h.q.hX h.q.ha ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x2 d1x3 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
     ·rcases step53 r (21) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 2 h.q.he.2 h.q.ha hg lm d0x0 d1x1 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 27 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 27 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x3
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x4 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5 d1x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 3 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d1x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 4 ie high.w2 d0x0 d0x1 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 4 ie high.w2 d0x0 d0x1 d1x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
theorem pointF32_1_63:Rules53 .f 32 ⟨17662273,17810434,-16729549,4841073,8981588,-13822061,-1702505,0,2884682,21100895,251475,2104480,-6676885,0,467304,0,160257⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 0 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.pay.pos av ezr erz t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.limit h.pay.pos ut ez t0 y0 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.limit ut erz t0 y0 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 9 ζ h.q.hc h.q.hL h.b0 h.limit h.pay.pole.1 re ut ez ezr erz t0 y0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 re ut erz t0 y0 d0x0 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 11 ζ h.q.hc h.q.hL h.b0 h.limit h.pay.pole.1 re ut ez ezr erz t0 y0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 12 ζ h.q.hc h.q.hL h.b0 h.limit h.pay.pole.1 re ut ez ezr erz t0 y0 d0x0 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.pay.pos h.pay.floor ezr erz t0 y0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 av ezr erz t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz t0 y0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 17 ζ h.q.hc h.q.hL h.q.hi h.b0 h.limit h.pay.pole.1 un ue ez ezr erz t0 y0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 18 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.pay.pole.1 ut av ue ezr erz t0 y0 d1x2 d1x3
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 0 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.b0 h.pay.pole.1 un ue ay ezr t0 y0 d0x0 d1x3 d2x0
     ·rcases step53 p (62) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 1 ζ h.q.hc h.q.hL h.b0 h.oddLimit re ut ar t0 y0 d0x0 d1x0 d1x3 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 19 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 ut ez erz t0 y0 d0x0 d1x0 d1x3 d3x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 0 h.q.he.1 h.q.hv.2 t0 d0x0 d1x3 d3x0 d4x0 d4x1 vr
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 2 ζ h.q.hc h.q.hL h.b0 h.pay.pole.1 h.oddLimit un ue ez ezr t0 y0 d0x0 d1x3 d2x0 d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 20 ζ h.q.hc h.q.hL h.b0 h.limit ut erz t0 y0 d0x0 d1x0 d1x3 d3x0 d4x0 d5x0
        ·rcases step53 p (88) with d6x0|d6x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 1 h.q.hv.1 ez t0 d0x0 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 21 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 ut ez erz t0 y0 d0x0 d1x0 d1x3 d5x0 d7x0
         ·rcases step53 k (9) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 1 ζ h.q.hc h.q.hL h.q.hi h.b0 re ut ez erz y0 d1x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 re ut erz y0 d0x0 d1x0 d4x0 d7x0
    ·rcases step53 a (2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 23 ζ h.q.hc h.q.hL h.q.hi h.b0 h.limit h.pay.pole.1 un ue ezr erz t0 y0 d1x3 d2x0
     ·rcases step53 k (8) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 24 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.limit ut ez erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·rcases step53 p (88) with d4x0|d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 25 ζ h.q.hc h.q.hL h.b0 h.pay.pole.1 un ez ezr t0 y0 d0x0 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 26 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.limit ut ez erz y0 d0x0 d1x0 d1x3 d3x0 d5x0
       ·rcases step53 k (9) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit ut erz t0 y0 d1x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.limit ut ez erz y0 d0x0 d1x0 d2x0 d5x0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 0 h.q.hv.1 ez kwz tf d0x0
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz y0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos y0 d0x0 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 4 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.pay.pos h.pay.pole.1 y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ay y0 d1x0 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 5 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos h.pay.pole.1 kwz y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ez tf y0 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 tf y0 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 tf y0 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 tf y0 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 tf y0 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 tf y0 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.pay.pos uk y0 d0x0 d1x0 d2x0 d3x0 d3x2 d4x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos h.pay.pole.1 tf y0 d2x0 d2x3 d2x5 ve d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos h.pay.pole.1 kz tf y0 d2x0 d2x5 ve d3x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 1 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 5 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 1 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv cm hg ie z0x0 z0x1 d1x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 2 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 6 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.pay.pos h.pay.pole.1 av cm hg ie ef hw z0x1 d0x0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d0x0
    ·rcases step53 w (10) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 9 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.pos ut hg hk wax0 wax1 wax3 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 5 ζ h.q.hc h.q.he.1 h.b0 h.pay.pos um av hg ie hk wax0 wax1 wax3 d0x0 d1x0 d2x0 d3x2
      ·have vr:=hv d2x0
       rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 5 h.q.he.2 h.q.hv.2 hg wax0 d0x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 3 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 ie hk g0x0 wax1 wax3 d1x0 d2x0 d2x5 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 4 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos um ut ie hs g0x0 wax1 wax3 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 5 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ur ue ie hk g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 6 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av ur cm hs lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 10 ζ h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ur ie hk rv lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 11 ζ h.q.he.1 h.q.hi h.b0 h.pay.pos ut uv ie hk hs lmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 12 ζ h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ur ue ie hk y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 13 ζ h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ur ue cm ie hk lmu y d0x0 d1x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 14 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 15 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos un ut av hg la high.eq wax0 wax1 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um uv hg high.eq wax0 wax1 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 17 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk4 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d1x0 d2x0 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 1 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 18 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax2 d1x0 d2x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um uv hg high.eq wax0 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 20 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.pay.pos av lm high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 21 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.floor av ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 22 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (79) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 23 ζ h.q.hc h.b0 ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 24 ζ h.q.hc h.q.he.1 h.q.hi h.b0 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 25 ζ h.q.hc h.q.hi h.b0 h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 26 ζ h.q.hc h.q.hi h.q.ha h.b0 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 6 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 27 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 27 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 28 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 29 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 30 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 31 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
